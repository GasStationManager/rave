"""A bot for one repository: it gates pull requests, merges what the core
accepts, links roots and keeps the ledger.

Here a pull request is a number the bot hands out and a commit somebody
offers under it; a hosting service supplies both in a real deployment.
"""

from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import re
import shutil
import threading
import time
from datetime import datetime, timezone
from pathlib import Path

from . import djinn, shell
from .shell import Hub, ShellError, core

class Bot:
    def __init__(self, hub: Path | str, state: Path | str, main: str = "refs/heads/main",
                 build_timeout: float = 900, deps: Path | str | None = None):
        """`deps` is the project's dependencies, fetched and built by the
        operator for the manifest on main: a directory to be used as
        `.lake/packages`. A tree with contributed code in it sees it
        read-only, which only a sandbox can ensure."""
        self.hub = hub if isinstance(hub, Hub) else Hub(hub)
        self.state = Path(state)
        self.deps = Path(deps).resolve() if deps else None
        if self.deps and shutil.which("bwrap") is None:
            raise ShellError("a project with dependencies needs bwrap: without it a build of "
                             "contributed code could write into them")
        self.main = main
        self.build_timeout = build_timeout
        self.cache = self.state / "cache"
        self.manifests = self.state / "manifests"
        self.work = self.state / "work"
        self.ledger_path = self.state / "ledger.jsonl"
        self.state.mkdir(parents=True, exist_ok=True)
        self._guard, self._held = threading.RLock(), {}
        #: The entries this bot has written, for whoever reports them.
        self.written: list[dict] = []
        #: Called with the PR number after the gate and before the merge.
        self.before_merge = lambda pr: None
        #: How to read what a project's `[merge]` section asks about: called
        #: with the pull request and the commit after the gate accepted,
        #: answers {"checks": [...], "labels": [...]} as the hosting service
        #: has them now, a check's runs oldest first. None: this bot cannot.
        self.merge_facts = None

    @contextlib.contextmanager
    def _lock(self, name: str):
        """Hold the lock `name` of this state directory. Two bots on one
        state, or two threads with one bot, take turns. `state` guards the
        ledger and what is kept of builds, for the moment of a write; `link`
        guards the trusted tree, for the length of a link."""
        with self._guard:
            depth, f = self._held.get(name, (0, None))
            if depth == 0:
                f = open(self.state / f"{name}.lock", "w")
                fcntl.flock(f, fcntl.LOCK_EX)
            self._held[name] = (depth + 1, f)
            try:
                yield
            finally:
                self._held[name] = (depth, f)
                if depth == 0:
                    f.close()

    # ---- ledger ---------------------------------------------------------

    def ledger(self) -> list[dict]:
        if not self.ledger_path.exists():
            return []
        return [json.loads(l) for l in self.ledger_path.read_text().splitlines() if l]

    def record(self, event: str, **fields) -> dict:
        """Append one entry. Each carries the digest of the line before it."""
        with self._lock("state"):
            lines = self.ledger_path.read_bytes().splitlines() if self.ledger_path.exists() else []
            entry = {"seq": len(lines),
                     "time": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                     "event": event,
                     "prev": hashlib.sha256(lines[-1]).hexdigest() if lines else "",
                     **fields}
            with open(self.ledger_path, "ab") as f:
                f.write(json.dumps(entry, sort_keys=True).encode() + b"\n")
            self.written.append(entry)
            return entry

    def open_pr(self, author: str, number: int | None = None) -> int:
        """Hand out the next pull request number; or, where the hosting
        service numbers pull requests, note that `number` is `author`'s. The
        first account noted for a number keeps it."""
        with self._lock("state"):
            if number is None:
                number = 1 + sum(1 for e in self.ledger() if e["event"] == "opened")
            elif self.author_of(number) is not None:
                return number
            self.record("opened", pr=number, author=author)
            return number

    def recover(self, grace: float = 600, depth: int = 200) -> list[dict]:
        """Note the bot's commits on main that the ledger has no entry for.
        The bot moves main first and writes the entry after, so a bot that
        is stopped in between leaves such a commit. The entry made here says
        what main shows (the commit, its parents, its subject) and that it
        was found, not made. A commit younger than `grace` seconds is left
        alone: its bot may still be about to write. Only the newest `depth`
        commits are looked at."""
        with self._lock("state"):
            known = {e.get("commit") for e in self.ledger()}
            log = self.hub.out("log", "--first-parent", "-n", str(depth), "--format=%H%x00%P%x00%ct%x00%s",
                               self.hub.rev(self.main))
            found = []
            for line in reversed(log.splitlines()):
                commit, parents, when, subject = line.split("\0", 3)
                parents = parents.split()
                kind = re.fullmatch(r"(Merge) P([1-9][0-9]*)|Excise P[1-9][0-9]*(, P[1-9][0-9]*)*: .*"
                                    r"|Link R[1-9][0-9]*: .*", subject)
                if commit in known or not kind or not parents or time.time() - int(when) < grace:
                    continue
                entry = {"commit": commit, "base": parents[0], "subject": subject}
                if kind.group(1) == "Merge" and len(parents) == 2:
                    entry.update(pr=int(kind.group(2)), head=parents[1])
                found.append(self.record("recovered", **entry))
            return found

    def author_of(self, pr: int) -> str | None:
        for e in self.ledger():
            if e["event"] == "opened" and e["pr"] == pr:
                return e["author"]
        return None

    # ---- builds ---------------------------------------------------------
    #
    # What is kept of a build is its build directory and nothing else: no
    # sources, no configuration, no links. A tree to build in always gets
    # its sources from git. The digests the kept files must have are held
    # apart from them, where no build has ever been able to write.

    def _give_deps(self, dir: Path) -> None:
        """Let a tree that will hold contributed code see the dependencies.
        It gets a link to where its builds find them (`shell.DEPS_AT`): a
        build is confined to the tree and sees the same paths on every
        machine. Outside a build the link leads nowhere, and nothing
        follows it: what reads the tree afterwards is told where the
        dependencies are."""
        link = dir / ".lake" / "packages"
        if self.deps and not link.is_symlink() and not link.exists():
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(shell.DEPS_AT)

    def _intact(self, commit: str) -> bool:
        m = self.manifests / f"{commit}.json"
        return (m.is_file() and (self.cache / commit).is_dir()
                and json.loads(m.read_text()) == shell.artifacts(self.cache / commit))

    def _keep(self, dir: Path, commit: str, replace: bool = False) -> Path:
        """Keep the build directory of the tree `dir` as the build of
        `commit`: its plain files, copied. A build already kept stays,
        unless `replace`."""
        dest = self.cache / commit
        with self._lock("state"):
            if self._intact(commit) and not replace:
                return dest
            shell.remove(dest)
            tmp = shell.fresh_dir(self.work)
            found = {f: h for f, h in shell.tree_artifacts(dir, copy_to=tmp).items()
                     if h != shell.NOT_A_FILE}
            for d in (self.cache, self.manifests):
                d.mkdir(parents=True, exist_ok=True)
            listing = self.manifests / f"{commit}.json"
            listing.with_suffix(".tmp").write_text(json.dumps(found))
            listing.with_suffix(".tmp").replace(listing)
            tmp.rename(dest)
        return dest

    def built(self, commit: str, again: bool = False) -> Path:
        """The build directory of `commit`'s tree. Compiled files are reused
        from an ancestor's build when the tree only grew since, and only if
        they are as the bot left them.

        A contributed module that does not build is left out, and so is what
        imports it: the build is of everything that builds. One merged file
        that fails or never ends, on this machine or from this day on, then
        costs the project that file and not its main. What a kept build left
        out is not tried again, unless `again`. The project's own modules
        must build."""
        dest = self.cache / commit
        if self._intact(commit) and not (again and self.unbuilt(commit)):
            return dest
        files = self.hub.files(commit)
        modules, skip = shell.modules_in(files), set()
        tmp = shell.fresh_dir(self.work)
        try:
            self.hub.export(commit, tmp)
            for anc in self.hub.out("rev-list", "--first-parent", "-n", "50", commit).split()[0 if again else 1:]:
                if self._intact(anc) and set(self.hub.files(anc)) <= set(files):
                    shell.artifacts(self.cache / anc, copy_to=tmp / ".lake" / "build")
                    if not again:
                        skip = set(self.unbuilt(anc))
                    break
            self._give_deps(tmp)
            _, log = shell.build_what_builds(tmp, [m for m in modules if m not in skip],
                                             self.build_timeout, deps=self.deps)
            if not shell.plain_build_dir(tmp):
                raise ShellError(f"the build of {commit} replaced its build directory by a link")
            missing = shell.unbuilt(tmp / ".lake" / "build", modules)
            own = [m for m in missing if m.split(".")[0] not in shell.CONTRIBUTED]
            if own:
                raise ShellError(f"main does not build at {commit}: {', '.join(own)}\n{log[-2000:]}")
            dest = self._keep(tmp, commit, replace=again)
            self._note_broken(commit, files, missing, log)
            return dest
        finally:
            shell.remove(tmp)

    def unbuilt(self, commit: str) -> list[str]:
        """The modules of `commit` that its kept build does not hold."""
        return shell.unbuilt(self.cache / commit, shell.modules_in(self.hub.files(commit)))

    def _broken(self, files: list[str], missing: list[str]) -> dict:
        """Which pull requests the modules `missing` came with."""
        paths = [f for f in files if f.endswith(".lean") and shell.module_of(f) in set(missing)]
        return {"modules": sorted(missing), **core({"op": "remove", "base_files": files, "missing": paths})}

    def _note_broken(self, commit: str, files: list[str], missing: list[str], log: str) -> None:
        """One ledger entry for each pull request first seen not to build."""
        if not missing:
            return
        with self._lock("state"):
            noted = {e["pr"] for e in self.ledger() if e["event"] == "broken"}
            broken = self._broken(files, missing)["removed"]
            for pr in broken:
                if pr not in noted:
                    mine = [m for m in missing if f"P{pr}" in m.split(".")]
                    # Which other broken pull requests its files import: a
                    # file that imports one that does not build has no fault
                    # of its own to show.
                    text = b"\n".join(self.hub.read(commit, f) for f in files
                                      if f.endswith(".lean") and shell.module_of(f) in mine).decode(errors="replace")
                    named = {int(n) for n in re.findall(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?\w+\.P(\d+)\b",
                                                        text, re.M)}
                    self.record("broken", pr=pr, author=self.author_of(pr), at=commit, modules=mine,
                                imports=sorted(named & set(broken) - {pr}), log_tail=log[-2000:])

    def _search_path(self, commit: str) -> str:
        return shell.search_path(self.built(commit), self.deps)

    # ---- the gate -------------------------------------------------------

    def observe(self, pr: int, main: str, head: str) -> tuple[dict, str | None]:
        cfg = djinn.apply_profile(self.hub.config(main))
        tree = self.hub.merge_tree(main, head)
        request = {
            "op": "gate", "pr": pr,
            "base_files": self.hub.files(main),
            "roots": cfg.get("roots", []),
            "config": cfg.get("gate", {}),
            "mergeable": tree is not None,
            "changes": self.hub.changes(main, tree) if tree else [],
        }
        return request, tree

    def answered(self, pr: int, head: str, main: str, since: str) -> dict | None:
        """The ledger entry that already answers an event of time `since`
        asking for `head` to be gated as `pr`: this head was merged; or it
        was judged on this main after the event, and nothing the judgement
        read has changed. Two events of one pull request can each start a
        job that ends up at the same head (a push and a marking ready close
        together); the second job has nothing left to decide."""
        at = lambda t: datetime.fromisoformat(t.replace("Z", "+00:00"))
        for e in reversed(self.ledger()):
            if e.get("pr") != pr or e.get("head") != head:
                continue
            if e["event"] == "merged":
                return e
            if e["event"] == "held":
                # Accepted and waiting. What it waits for is outside the
                # ledger and may have changed: that is no answer.
                return None
            if e["event"] == "gate" and not e.get("dry_run") and e.get("base") == main and at(e["time"]) >= at(since):
                return e
        return None

    def last_word(self, pr: int, head: str) -> dict | None:
        """The ledger's newest entry on `head` of `pr`: merged, held, or a
        gate's decision. None if it was never judged."""
        for e in reversed(self.ledger()):
            if e.get("pr") == pr and e.get("head") == head and \
                    (e["event"] in ("merged", "held") or e["event"] == "gate" and not e.get("dry_run")):
                return e
        return None

    def submit(self, pr: int, head: str, dry_run: bool = False, since: str | None = None,
               resume: bool = False, past_holds: bool = False) -> dict:
        """Gate `head` as pull request `pr` and, if accepted, merge exactly
        the tree that was checked. With `since`, the time of the event that
        asks for it, nothing is done if the ledger answers it already.

        A project may hold an accepted contribution (`[merge]` in main's
        `rave.toml`): it is then recorded as held and not merged. `resume`
        is for an event that may have lifted a hold and changed nothing
        else (a label, a check that finished): nothing is done if this
        commit is merged, or was refused. A commit that is held is gated,
        and so is one never judged: the event that should have had it gated
        may have been lost. `past_holds` is a maintainer going on past the
        holds."""
        head = self.hub.rev(head)
        last = None if dry_run else self.last_word(pr, head)
        was_held = last if last and last["event"] == "held" else None
        if resume and last and (last["event"] == "merged" or
                                last["event"] == "gate" and (last.get("decision") or {}).get("decision") != "accept"):
            return {"pr": pr, "head": head, "decision": "idle"}
        if since and not dry_run:
            e = self.answered(pr, head, self.hub.rev(self.main), since)
            if e:
                return {"pr": pr, "head": head, "decision": "answered", "by": e["seq"], "event": e["event"],
                        "was": (e.get("decision") or {}).get("decision") if e["event"] == "gate" else "accept"}
        while True:
            main = self.hub.rev(self.main)
            cfg = self.hub.config(main)
            if djinn.is_djinn(cfg):
                result = self._submit_djinn(pr, head, main, cfg, dry_run, past_holds, was_held)
                if result.get("decision") == "raced":
                    continue
                return result
            shell.check_toolchain(self.hub, main)
            request, tree = self.observe(pr, main, head)
            reply = core(request)
            cand, build = None, None
            try:
                if reply["decision"] == "need_build":
                    # The sources are the merged tree as git has it; of the
                    # build of main only the compiled files are taken over.
                    cand = shell.fresh_dir(self.work)
                    self.hub.export(tree, cand)
                    before = shell.artifacts(self.built(main), copy_to=cand / ".lake" / "build")
                    self._give_deps(cand)
                    t0 = time.monotonic()
                    ok, log = shell.build(cand, reply["modules"], self.build_timeout, confine=True, deps=self.deps)
                    tampered = shell.changed(before, shell.tree_artifacts(cand))
                    if not shell.plain_build_dir(cand):
                        tampered = tampered or [".lake/build"]
                    probes = []
                    if ok and not tampered:
                        try:
                            probes = shell.probe(shell.lean_path(cand, self.deps), reply["modules"],
                                                 request["config"], self.build_timeout)
                        except ShellError as e:
                            self.record("gate_error", pr=pr, head=head, base=main, detail=str(e)[-2000:])
                            raise
                    build = {"ok": ok, "seconds": round(time.monotonic() - t0, 2),
                             "log_tail": "" if ok else log[-2000:]}
                    if not ok:
                        # The end of the log alone is often the middle of a goal.
                        build["errors"] = shell.first_errors(log)
                        kept = self.state / "logs" / f"P{pr}.log"
                        kept.parent.mkdir(parents=True, exist_ok=True)
                        kept.write_text(log)
                    request.update(build_ok=ok, probes=probes, tampered=tampered)
                    reply = core(request)
                self.record("gate", pr=pr, author=self.author_of(pr), head=head, base=main,
                            changes=request["changes"], decision=reply, build=build, dry_run=dry_run)
                result = {"pr": pr, "head": head, "base": main, **reply, "build": build}
                if build and not build["ok"]:
                    result["build"] = {**build, "log_file": str(kept)}     # here, so not in the ledger
                if reply["decision"] != "accept" or dry_run:
                    return result
                held = self._hold_if_needed(pr, head, main, result, past_holds, was_held)
                if held is not None:
                    return held
                commit = self.hub.commit_tree(tree, [main, head], f"Merge P{pr}")
                self.before_merge(pr)
                if not self.hub.cas(self.main, commit, main):
                    # Main moved since the check. Nothing was merged; check again.
                    self.record("raced", pr=pr, base=main)
                    continue
                self._keep(cand, commit)
                rule = self.hub.config(main).get("merge") or {}
                self.record("merged", pr=pr, commit=commit, base=main, head=head,
                            **({"past_holds": True} if rule and past_holds else {}))
                return {**result, "commit": commit}
            finally:
                if cand:
                    shell.remove(cand)

    def _hold_if_needed(self, pr: int, head: str, main: str, result: dict,
                        past_holds: bool, was_held: dict | None) -> dict | None:
        """Hold an accepted contribution when main's merge rule says so.

        If the checks the rule asks about cannot be read, the contribution
        stays held and the job fails, so a later event looks again.
        """
        rule = self.hub.config(main).get("merge") or {}
        if not rule or past_holds:
            return None
        if self.merge_facts is None:
            raise ShellError("this project holds merges ([merge] in rave.toml on main), and this bot "
                             "was not told how to read what it asks about (--merge-facts)")
        try:
            facts = self.merge_facts(pr, head)
        except ShellError as e:
            self.record("held", pr=pr, head=head, base=main,
                        reasons=[{"code": "unread", "detail": str(e)[-500:]}])
            raise
        hold = core({"op": "hold", "merge": rule, **facts})
        if not hold["merge"]:
            self.record("held", pr=pr, head=head, base=main, reasons=hold["reasons"])
            return {**result, "decision": "held", "reasons": hold["reasons"],
                    "repeat": bool(was_held) and was_held.get("reasons") == hold["reasons"]}
        return None

    # ---- reading main back ---------------------------------------------

    def _submit_djinn(self, pr: int, head: str, main: str, cfg: dict, dry_run: bool,
                      past_holds: bool, was_held: dict | None) -> dict:
        """Gate a Djinn pull request: path rules, then the checks of its kind."""
        tree = self.hub.merge_tree(main, head)
        changes = self.hub.changes(main, tree) if tree else []
        request = djinn.gate_request(pr, self.hub.files(main), cfg.get("roots", []),
                                     changes, tree is not None)
        reply = core(request)
        cand, build, obs, log = None, None, None, ""
        try:
            if reply["decision"] == "need_build":
                cand = shell.fresh_dir(self.work)
                self.hub.export(tree, cand)
                t0 = time.monotonic()
                try:
                    obs = djinn.observe_pr(cand, pr, changes, cfg, self.build_timeout,
                                           author=self.author_of(pr), author_of=self.author_of)
                    ok = True
                    log = str((obs or {}).get("log") or "")
                except djinn.ToolError as e:
                    # The gate could not observe. Do not record a refusal:
                    # the same commit is judged again once the tools work.
                    self.record("gate_error", pr=pr, head=head, base=main, detail=str(e)[-2000:])
                    raise
                except ShellError as e:
                    obs, ok, log = None, False, str(e)
                # The verifier's log is kept only if the core refuses. A verify
                # that exits 0 can still be refused, so the decision is the test.
                build = {"ok": ok, "seconds": round(time.monotonic() - t0, 2),
                         "log_tail": ""}
                request = djinn.gate_request(pr, self.hub.files(main), cfg.get("roots", []),
                                             changes, True, built=ok, observation=obs)
                reply = core(request)
                if reply["decision"] != "accept" and log:
                    build["log_tail"] = log[-2000:]
                    build["errors"] = shell.first_errors(log) or [log[-2000:]]
                    kept = self.state / "logs" / f"P{pr}.log"
                    kept.parent.mkdir(parents=True, exist_ok=True)
                    kept.write_text(log)
            tools = (obs or {}).get("tools") if obs else None
            self.record("gate", pr=pr, author=self.author_of(pr), head=head, base=main,
                        changes=changes, decision=reply, build=build, dry_run=dry_run,
                        **({"tools": tools} if tools else {}))
            result = {"pr": pr, "head": head, "base": main, **reply, "build": build}
            if tools:
                result["tools"] = tools
            if build and log and reply["decision"] != "accept":
                result["build"] = {**build, "log_file": str(self.state / "logs" / f"P{pr}.log")}
            if reply["decision"] != "accept" or dry_run:
                return result
            held = self._hold_if_needed(pr, head, main, result, past_holds, was_held)
            if held is not None:
                return held
            commit = self.hub.commit_tree(tree, [main, head], f"Merge P{pr}")
            self.before_merge(pr)
            if not self.hub.cas(self.main, commit, main):
                self.record("raced", pr=pr, base=main)
                return {"pr": pr, "head": head, "decision": "raced"}
            rule = self.hub.config(main).get("merge") or {}
            self.record("merged", pr=pr, commit=commit, base=main, head=head,
                        **({"past_holds": True} if rule and past_holds else {}))
            return {**result, "commit": commit}
        finally:
            if cand:
                shell.remove(cand)

    def contributions(self, main: str | None = None) -> dict:
        """The manifests of the contributions on main, from main alone."""
        main = main or self.hub.rev(self.main)
        cfg = djinn.apply_profile(self.hub.config(main))
        files = self.hub.files(main)
        if djinn.is_djinn(cfg):
            tmp = shell.fresh_dir(self.work)
            try:
                self.hub.export(main, tmp)
                reply = djinn.manifests_from_tree(tmp, files, cfg.get("roots", []))
            finally:
                shell.remove(tmp)
            return {"main": main, "roots": cfg.get("roots", []), "files": files,
                    "config": cfg.get("gate", {}), "broken": {"modules": [], "removed": []},
                    **reply}
        missing = shell.unbuilt(self.built(main), shell.modules_in(files))
        mods = [m for m in shell.modules_in(files) if m.startswith("Contrib.") and m not in missing]
        probes = shell.probe(self._search_path(main), mods, cfg.get("gate", {}), self.build_timeout)
        reply = core({"op": "manifests", "roots": cfg.get("roots", []), "base_files": files,
                      "config": cfg.get("gate", {}), "probes": probes})
        return {"main": main, "roots": cfg.get("roots", []), "files": files,
                "config": cfg.get("gate", {}), "broken": self._broken(files, missing), **reply}

    def status(self, level: str = "compiled", again: bool = False) -> dict:
        """What is solved and what is open, over the contributions that
        build. With `again`, those that did not are tried once more first."""
        if again:
            self.built(self.hub.rev(self.main), again=True)
        c = self.contributions()
        reply = core({"op": "status", "roots": c["roots"], "contributions": c["contributions"],
                      "level": level})
        return {"main": c["main"], "level": level, "roots": c["roots"],
                "contributions": c["contributions"], "unreadable": c["refused"],
                "broken": c["broken"], **reply}

    # ---- link -----------------------------------------------------------

    def _next_revision(self, main: str) -> int:
        """One more than every revision main has ever held. A number names
        one link for good: it is not used again after an excision removed
        the link it named, so a record that names a revision names that
        link and no later one."""
        added = self.hub.out("log", "--format=", "--name-only", "--diff-filter=A", main, "--", "Link")
        used = [int(m.group(1)) for name in added.split()
                if (m := re.fullmatch(r"Link/R(\d+)\.lean", name))]
        return 1 + max(used, default=0)

    def link(self, root: str, level: str = "compiled", selection: list | None = None) -> dict:
        """Assemble `root`, check the result on a build made from nothing,
        write the root term out as text, have the strong tier judge that
        text, and commit the link with its challenge and, if the strong tier
        accepted it, its records. If the project names a program for the
        root, build it from the same text."""
        with self._lock("link"):
            return self._link(root, level, selection)

    def _link(self, root: str, level: str, selection: list | None) -> dict:
        c = self.contributions()
        main, files = c["main"], c["files"]
        if djinn.is_djinn(self.hub.config(main)):
            return self._link_djinn(root, c)
        entry = next((p for p in self.hub.config(main).get("program", []) if p["root"] == root), None)
        revision = self._next_revision(main)
        request = {"op": "link", "contributions": c["contributions"], "root": root,
                   "level": level, "revision": revision, "base_files": files,
                   "config": c["config"]}
        if selection is not None:
            request["selection"] = selection
        plan = core(request)
        if not plan["ok"]:
            self.record("link", root=root, base=main, ok=False, reason="no link")
            return {"ok": False, "reason": "no link"}
        # The challenge is written once the link is built: it imports the
        # specification modules the link reaches, and which those are is
        # read off the build.
        added = {plan["path"]: plan["text"],
                 plan["comparator_path"]: json.dumps(plan["comparator"], indent=2) + "\n"}
        paranoid = bool(c["config"].get("paranoid", True))
        strong = {"ran": False, "accepted": None, "outcome": None, "paranoid": paranoid, "log_tail": ""}
        program, covered, spec = None, [], []
        dir, out = (shell.fresh_dir(self.work) for _ in range(2))
        term = f"{plan['module']}.term"
        try:
            self.hub.export(main, dir)
            self._give_deps(dir)
            for path, text in added.items():
                (dir / path).parent.mkdir(parents=True, exist_ok=True)
                (dir / path).write_text(text)
            ok, log = shell.build(dir, [plan["module"]], self.build_timeout, confine=True, deps=self.deps)
            if ok and not shell.plain_build_dir(dir):
                ok, log = False, "the build replaced its build directory by a link"
            probes, todo = [], [plan["module"]] if ok else []
            while todo:
                new = shell.probe(shell.lean_path(dir, self.deps), todo, c["config"], self.build_timeout)
                probes += new
                seen = {p["module"] for p in probes}
                todo = sorted({i for p in new for i in p.get("imports", [])
                               if i.split(".")[0] in shell.MODULE_DIRS} - seen)
            if ok:
                exported, elog = shell.export_root(dir, plan["module"], term, out, self.build_timeout, deps=self.deps)
                if not exported:
                    raise ShellError(f"the link could not be exported:\n{elog[-2000:]}")
                # From here on nothing is read from the build: the judge and
                # the generator work in a tree that holds the specification
                # alone, and the contributed terms reach them as text.
                covered = shell.uses(out / "main.export", term, self.build_timeout)
                named = sorted({b["contrib"] for b in plan["bindings"]})
                if not set(named) <= set(covered):
                    raise ShellError(f"the export of the link does not hold the terms it names: "
                                     f"{sorted(set(named) - set(covered))}")
                tdir = self._trusted(main, files)
                challenge = core({"op": "challenge", "revision": revision, "root": root,
                                  "base_files": files,
                                  "reached": sorted(p["module"] for p in probes)})
                spec = challenge["modules"]
                added[plan["challenge_path"]] = challenge["text"]
                for path in (plan["challenge_path"], plan["comparator_path"]):
                    (tdir / path).parent.mkdir(parents=True, exist_ok=True)
                    (tdir / path).write_text(added[path])
                rivals = self._declared_elsewhere(tdir, files, spec, root, c["config"])
                if rivals:
                    # The challenge names the root, and a name says which
                    # statement is meant only while one module declares it.
                    outcome = None
                    check = {"ok": False, "code": "root_ambiguous",
                             "detail": f"{root} is also declared by {', '.join(rivals)}, which this "
                                       f"link does not reach: a root's name must be declared once"}
                else:
                    outcome, slog = shell.strong_check(tdir, plan["comparator_path"], paranoid,
                                                       export=out / "main.export")
                    strong.update(ran=outcome != "unavailable", outcome=outcome,
                                  accepted={"accepted": True, "rejected": False}.get(outcome),
                                  log_tail=slog[-1500:])
                if rivals:
                    pass
                elif outcome == "error":
                    # Started, and no verdict. That is not the same as a
                    # judge that cannot run here: nothing is published.
                    check = {"ok": False, "code": "strong_error",
                             "detail": "the strong check was started and gave no verdict"}
                else:
                    check = core({"op": "check_link", "config": c["config"], "root": root,
                                  "revision": revision, "module": plan["module"], "probes": probes,
                                  "bindings": plan["bindings"], "uses": covered,
                                  "strong": strong["accepted"]})
            else:
                check = {"ok": False, "code": "build_failed", "detail": log[-2000:]}
            if check["ok"] and entry:
                imports = sorted({i for p in probes for i in p.get("imports", [])
                                  if i.split(".")[0] not in shell.CONTRIBUTED} | {entry["module"]})
                program = self._program(out, tdir, imports, term, root, entry["run"], revision)
            result = {"root": root, "base": main, "revision": revision, "path": plan["path"],
                      "bindings": plan["bindings"], "covers": covered, "strong": strong,
                      "spec": spec, "program": program, **check}
            if check["ok"]:
                # What was judged, in full, in the record of the link and in
                # the record of each contribution it covers: a contribution's
                # record still says what it says when the link is gone.
                evidence = {"root": root, "revision": revision, "bindings": plan["bindings"],
                            "covers": covered, "spec": spec, "commit": main,
                            "toolchain": shell.toolchain(),
                            "checker": "lake comparator" + (" --paranoid" if paranoid else ""),
                            "config": plan["comparator_path"]}
                record = dict(evidence)
                if program and program["ok"]:
                    record["program"] = {k: program[k] for k in
                                         ("sha256", "c_sha256", "export_sha256", "run", "imports", "generator")}
                for path in check["records"]:
                    added[path] = json.dumps(
                        record if path == f"verified/R{revision}.json"
                        else {"covered_by": f"R{revision}", **evidence},
                        indent=2, sort_keys=True) + "\n"
                tree = self.hub.edit_tree(main, {p: t.encode() for p, t in added.items()}, [])
                commit = self.hub.commit_tree(tree, [main], f"Link R{revision}: {root}")
                if not self.hub.cas(self.main, commit, main):
                    raise ShellError("main moved while linking; link again")
                result["commit"] = commit
                if program and program["ok"]:
                    # Only a link that is on main has a program to show.
                    program["path"] = str(self._publish(out, self.state / "programs" / f"R{revision}"))
        finally:
            for d in (dir, out):
                shell.remove(d)
        self.record("link", **result)
        return {**result, "text": plan["text"]}

    def _link_djinn(self, root: str, c: dict) -> dict:
        """Assemble a Djinn root from witnesses. The composition proof must
        already be a merged, proved contribution: a pending plan does not
        solve the root, so the core's link finds no witness until then."""
        request = {"op": "link", "contributions": c["contributions"], "root": root,
                   "level": "compiled", "revision": 0, "base_files": c["files"],
                   "config": c["config"]}
        plan = core(request)
        if plan["ok"]:
            selection = djinn.link_selection(c["contributions"], plan["bindings"])
            if selection is not None:
                plan = core({**request, "selection": selection})
        if not plan["ok"]:
            self.record("link", root=root, base=c["main"], ok=False, reason="no link")
            return {"ok": False, "reason": "no link"}
        self.record("link", root=root, base=c["main"], ok=True, backend="djinn",
                    bindings=plan["bindings"])
        return {"ok": True, "root": root, "bindings": plan["bindings"],
                "backend": "djinn",
                "note": "Djinn link is the assembled crate; the composition contribution "
                        "already re-ran verification. Lean comparator is not used."}

    # ---- programs -------------------------------------------------------

    def _declared_elsewhere(self, tdir: Path, files: list[str], spec: list[str], root: str,
                            config: dict) -> list[str]:
        """The specification modules on main, outside `spec`, that declare
        `root` too. A project may hold specifications that do not load
        together, and the challenge imports only the one the link is built
        on: so that the root's name still means one statement, no other
        module may declare it. Read by the trusted probe from a build in the
        trusted tree. With one specification there is nothing to read."""
        others = [m for m in shell.modules_in(files)
                  if m.split(".")[0] == "Spec" and m not in spec]
        if not others:
            return []
        ok, log = shell.build(tdir, others, self.build_timeout)
        if not ok:
            raise ShellError("the specification does not build:\n" + "\n".join(shell.first_errors(log))
                             + f"\n{log[-1500:]}")
        probes = shell.probe(shell.lean_path(tdir, self.deps), others, config, self.build_timeout)
        return sorted(p["module"] for p in probes
                      if any(d.get("name") == root for d in p.get("declarations", [])))

    def _trusted(self, main: str, files: list[str]) -> Path:
        """The tree that holds the part of main no contributor wrote, and
        nothing else. It is kept between links, so the specification and the
        dependencies' object code are built once. Only trusted steps write
        to it: the judge, the generator and builds of the specification."""
        tdir = self.state / "trusted"
        keep = [f for f in files if f.split("/")[0] == "Spec" or f in shell.TRUSTED_FILES]
        # Compiled files are kept only while the build files they were made
        # under are the same.
        made_under = hashlib.sha256(b"\0".join(
            f.encode() + b"\0" + self.hub.read(main, f) for f in sorted(keep)
            if f in shell.TRUSTED_FILES and f != "rave.toml")).hexdigest()
        stamp = tdir / ".lake" / "rave-made-under"
        if not stamp.exists() or stamp.read_text() != made_under:
            shell.remove(tdir)
        tdir.mkdir(parents=True, exist_ok=True)
        for old in tdir.iterdir():
            if old.name != ".lake":
                shell.remove(old) if old.is_dir() else old.unlink()
        self.hub.export(main, tdir, keep)
        if not stamp.exists():
            (tdir / ".lake").mkdir(exist_ok=True)
            if self.deps:
                # Its own files, not a link: the judge's sandbox does not
                # follow one out of the tree.
                shell.link_tree(self.deps, tdir / ".lake" / "packages")
            stamp.write_text(made_under)
        return tdir

    def _program(self, out: Path, tdir: Path, imports: list[str],
                 term: str, root: str, run: str, revision: int) -> dict:
        """The program of a link whose export is in `out`, built in the
        trusted tree `tdir`."""
        program = shell.generate(tdir, out, imports, term, root, run,
                                 f"RaveProgram.R{revision}", self.build_timeout)
        if program["ok"]:
            program["imports"] = imports
        return program

    def _publish(self, out: Path, keep: Path) -> Path:
        """Move a generated program and what it was made from to `keep`, all
        of it or none. Gives the path of the executable."""
        tmp = shell.fresh_dir(self.work)
        for name in ("program", "program.c", "report.json", "hints.json"):
            shutil.move(out / name, tmp / name)
        with self._lock("state"):
            shell.remove(keep)
            keep.parent.mkdir(parents=True, exist_ok=True)
            tmp.rename(keep)
        return keep / "program"

    def program(self, revision: int) -> dict:
        """Build the program of link `revision` again, from `main` alone, and
        compare it with what the link recorded. The program the link made is
        left as it is: this one is kept apart, under `rebuilt/`."""
        with self._lock("link"):
            return self._rebuild(revision)

    def _rebuild(self, revision: int) -> dict:
        main = self.hub.rev(self.main)
        files = self.hub.files(main)
        path = f"verified/R{revision}.json"
        if path in files:
            record = json.loads(self.hub.read(main, path))
        else:
            record = next((e for e in reversed(self.ledger()) if e["event"] == "link"
                           and e.get("revision") == revision and e.get("ok")), {})
        recorded = record.get("program")
        if f"Link/R{revision}.lean" not in files or not recorded or not recorded.get("run"):
            return {"ok": False, "reason": f"no program is recorded for link R{revision}"}
        module = f"Link.R{revision}"
        dir, out = (shell.fresh_dir(self.work) for _ in range(2))
        try:
            self.hub.export(main, dir)
            self._give_deps(dir)
            ok, log = shell.build(dir, [module], self.build_timeout, confine=True, deps=self.deps)
            if not ok:
                return {"ok": False, "reason": "the link does not build", "detail": log[-2000:]}
            ok, log = shell.export_root(dir, module, f"{module}.term", out, self.build_timeout, deps=self.deps)
            if not ok:
                return {"ok": False, "reason": "the link could not be exported", "detail": log[-2000:]}
            program = self._program(out, self._trusted(main, files), recorded["imports"],
                                    f"{module}.term", record["root"], recorded["run"], revision)
            if program["ok"]:
                program["same"] = {k: program[k] == recorded.get(k)
                                   for k in ("export_sha256", "c_sha256", "sha256")}
                program["path"] = str(self._publish(out, self.state / "rebuilt" / f"R{revision}"))
        finally:
            for d in (dir, out):
                shell.remove(d)
        return program

    # ---- excision -------------------------------------------------------

    def excise(self, pr: int | None, reason: str) -> dict:
        """Remove a contribution and everything that imports it. With no
        `pr`: remove every pull request with a file that does not build.

        A pull request that does not build is removed whole, since nothing
        can be read off it. What imported it does not build either; it
        stays, listed as broken, until it is removed the same way."""
        c = self.contributions()
        main, broken = c["main"], c["broken"]["removed"]
        if pr is None or pr in broken:
            reply = core({"op": "remove", "base_files": c["files"], "ids": broken if pr is None else [pr]})
        else:
            reply = core({"op": "excise", "contributions": c["contributions"], "id": pr,
                          "base_files": c["files"]})
        if djinn.is_djinn(self.hub.config(main)) and reply.get("removed"):
            extra = core({"op": "djinn_excise", "base_files": c["files"], "ids": reply["removed"]})
            reply = {**reply, "paths": extra["paths"]}
        if not reply["removed"]:
            return {**reply, "commit": None}
        tree = self.hub.edit_tree(main, {}, reply["paths"])
        names = ", ".join(f"P{n}" for n in reply["removed"])
        commit = self.hub.commit_tree(tree, [main], f"Excise {names}: {reason}")
        if not self.hub.cas(self.main, commit, main):
            raise ShellError("main moved while excising; try again")
        self.record("excised", pr=pr, removed=reply["removed"], paths=reply["paths"],
                    reason=reason, base=main, commit=commit,
                    authors={str(n): self.author_of(n) for n in reply["removed"]})
        return {**reply, "commit": commit}
