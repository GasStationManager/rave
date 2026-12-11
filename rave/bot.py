"""A bot for one repository: it gates pull requests, merges what the core
accepts, links roots and keeps the ledger.

Here a pull request is a number the bot hands out and a commit somebody
offers under it; a hosting service supplies both in a real deployment.
"""

from __future__ import annotations

import hashlib
import json
import shutil
import time
from datetime import datetime, timezone
from pathlib import Path

from . import shell
from .shell import Hub, ShellError, core

MANIFEST = ".rave-compiled.json"


class Bot:
    def __init__(self, hub: Path | str, state: Path | str, main: str = "refs/heads/main",
                 build_timeout: float = 900, deps: Path | str | None = None):
        """`deps` is the project's dependencies, fetched and built by the
        operator for the manifest on main: a directory to be used as
        `.lake/packages`. A tree with contributed code in it sees it
        read-only, which only a sandbox can ensure."""
        self.hub = Hub(hub)
        self.state = Path(state)
        self.deps = Path(deps).resolve() if deps else None
        if self.deps and shutil.which("bwrap") is None:
            raise ShellError("a project with dependencies needs bwrap: without it a build of "
                             "contributed code could write into them")
        self.main = main
        self.build_timeout = build_timeout
        self.cache = self.state / "cache"
        self.work = self.state / "work"
        self.ledger_path = self.state / "ledger.jsonl"
        self.state.mkdir(parents=True, exist_ok=True)
        #: Called with the PR number after the gate and before the merge.
        self.before_merge = lambda pr: None

    # ---- ledger ---------------------------------------------------------

    def ledger(self) -> list[dict]:
        if not self.ledger_path.exists():
            return []
        return [json.loads(l) for l in self.ledger_path.read_text().splitlines() if l]

    def record(self, event: str, **fields) -> dict:
        """Append one entry. Each carries the digest of the line before it."""
        lines = self.ledger_path.read_bytes().splitlines() if self.ledger_path.exists() else []
        entry = {"seq": len(lines),
                 "time": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                 "event": event,
                 "prev": hashlib.sha256(lines[-1]).hexdigest() if lines else "",
                 **fields}
        with open(self.ledger_path, "ab") as f:
            f.write(json.dumps(entry, sort_keys=True).encode() + b"\n")
        return entry

    def open_pr(self, author: str) -> int:
        number = 1 + sum(1 for e in self.ledger() if e["event"] == "opened")
        self.record("opened", pr=number, author=author)
        return number

    def author_of(self, pr: int) -> str | None:
        for e in self.ledger():
            if e["event"] == "opened" and e["pr"] == pr:
                return e["author"]
        return None

    # ---- builds ---------------------------------------------------------

    def _give_deps(self, dir: Path) -> None:
        """Let a tree that will hold contributed code see the dependencies.
        It gets a link, and its builds are confined to the tree itself."""
        link = dir / ".lake" / "packages"
        if self.deps and not link.is_symlink() and not link.exists():
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(self.deps)

    def _intact(self, dir: Path) -> bool:
        m = dir / MANIFEST
        return m.exists() and json.loads(m.read_text()) == shell.compiled(dir)

    def _keep(self, dir: Path, commit: str) -> Path:
        (dir / MANIFEST).write_text(json.dumps(shell.compiled(dir)))
        dest = self.cache / commit
        self.cache.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            shell.remove(dir)
        else:
            dir.rename(dest)
        return dest

    def workspace(self, commit: str) -> Path:
        """A directory holding `commit`'s tree, built. Sources always come
        from git; compiled files are reused from an ancestor's build when the
        tree only grew since, and only if they are as the bot left them."""
        dest = self.cache / commit
        if dest.exists():
            if self._intact(dest):
                return dest
            shell.remove(dest)
        files = self.hub.files(commit)
        tmp = shell.fresh_dir(self.work)
        self.hub.export(commit, tmp)
        for anc in self.hub.out("rev-list", "--first-parent", "-n", "50", commit).split()[1:]:
            old = self.cache / anc
            if old.exists() and self._intact(old) and set(self.hub.files(anc)) <= set(files):
                shutil.copytree(old / ".lake", tmp / ".lake", symlinks=True)
                break
        self._give_deps(tmp)
        ok, log = shell.build(tmp, shell.modules_in(files), self.build_timeout, confine=True)
        if not ok:
            shell.remove(tmp)
            raise ShellError(f"main does not build at {commit}:\n{log[-2000:]}")
        return self._keep(tmp, commit)

    # ---- the gate -------------------------------------------------------

    def observe(self, pr: int, main: str, head: str) -> tuple[dict, str | None]:
        cfg = self.hub.config(main)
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

    def submit(self, pr: int, head: str, dry_run: bool = False) -> dict:
        """Gate `head` as pull request `pr` and, if accepted, merge exactly
        the tree that was checked."""
        head = self.hub.rev(head)
        while True:
            main = self.hub.rev(self.main)
            shell.check_toolchain(self.hub, main)
            request, tree = self.observe(pr, main, head)
            reply = core(request)
            cand, build = None, None
            if reply["decision"] == "need_build":
                cand = shell.fresh_dir(self.work)
                shutil.copytree(self.workspace(main), cand, dirs_exist_ok=True, symlinks=True)
                before = shell.compiled(cand)
                for ch in request["changes"]:
                    target = (cand / ch["path"]).resolve()
                    if cand.resolve() not in target.parents:
                        raise ShellError(f"path leaves the workspace: {ch['path']}")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(self.hub.git("cat-file", "blob", ch["blob"]).stdout)
                t0 = time.monotonic()
                ok, log = shell.build(cand, reply["modules"], self.build_timeout, confine=True)
                probes = shell.probe(cand, reply["modules"], request["config"], self.build_timeout) if ok else []
                build = {"ok": ok, "seconds": round(time.monotonic() - t0, 2),
                         "log_tail": "" if ok else log[-2000:]}
                request.update(build_ok=ok, probes=probes,
                               tampered=shell.changed(before, shell.compiled(cand)))
                reply = core(request)
            self.record("gate", pr=pr, author=self.author_of(pr), head=head, base=main,
                        changes=request["changes"], decision=reply, build=build, dry_run=dry_run)
            result = {"pr": pr, "head": head, "base": main, **reply, "build": build}
            if reply["decision"] != "accept" or dry_run:
                if cand:
                    shell.remove(cand)
                return result
            commit = self.hub.commit_tree(tree, [main, head], f"Merge P{pr}")
            self.before_merge(pr)
            if not self.hub.cas(self.main, commit, main):
                # Main moved since the check. Nothing was merged; check again.
                self.record("raced", pr=pr, base=main)
                shell.remove(cand)
                continue
            self._keep(cand, commit)
            self.record("merged", pr=pr, commit=commit, base=main, head=head)
            return {**result, "commit": commit}

    # ---- reading main back ---------------------------------------------

    def contributions(self, main: str | None = None) -> dict:
        """The manifests of the contributions on main, from main alone."""
        main = main or self.hub.rev(self.main)
        cfg = self.hub.config(main)
        files = self.hub.files(main)
        mods = [m for m in shell.modules_in(files) if m.startswith("Contrib.")]
        probes = shell.probe(self.workspace(main), mods, cfg.get("gate", {}), self.build_timeout)
        reply = core({"op": "manifests", "roots": cfg.get("roots", []), "base_files": files,
                      "config": cfg.get("gate", {}), "probes": probes})
        return {"main": main, "roots": cfg.get("roots", []), "files": files,
                "config": cfg.get("gate", {}), **reply}

    def status(self, level: str = "compiled") -> dict:
        c = self.contributions()
        reply = core({"op": "status", "roots": c["roots"], "contributions": c["contributions"],
                      "level": level})
        return {"main": c["main"], "level": level, "roots": c["roots"],
                "contributions": c["contributions"], "unreadable": c["refused"], **reply}

    # ---- link -----------------------------------------------------------

    def link(self, root: str, level: str = "compiled", selection: list | None = None) -> dict:
        """Assemble `root`, check the result on a build made from nothing,
        write the root term out as text, have the strong tier judge that
        text, and commit the link with its challenge and, if the strong tier
        accepted it, its records. If the project names a program for the
        root, build it from the same text."""
        c = self.contributions()
        main, files = c["main"], c["files"]
        entry = next((p for p in self.hub.config(main).get("program", []) if p["root"] == root), None)
        revision = 1 + sum(1 for f in files if f.startswith("Link/R") and f.endswith(".lean"))
        request = {"op": "link", "contributions": c["contributions"], "root": root,
                   "level": level, "revision": revision, "base_files": files,
                   "config": c["config"]}
        if selection is not None:
            request["selection"] = selection
        plan = core(request)
        if not plan["ok"]:
            self.record("link", root=root, base=main, ok=False, reason="no link")
            return {"ok": False, "reason": "no link"}
        added = {plan["path"]: plan["text"],
                 plan["challenge_path"]: plan["challenge_text"],
                 plan["comparator_path"]: json.dumps(plan["comparator"], indent=2) + "\n"}
        paranoid = bool(c["config"].get("paranoid", True))
        strong = {"ran": False, "accepted": None, "paranoid": paranoid, "log_tail": ""}
        program = None
        dir, out = (shell.fresh_dir(self.work) for _ in range(2))
        term = f"{plan['module']}.term"
        try:
            self.hub.export(main, dir)
            self._give_deps(dir)
            for path, text in added.items():
                (dir / path).parent.mkdir(parents=True, exist_ok=True)
                (dir / path).write_text(text)
            ok, log = shell.build(dir, [plan["module"]], self.build_timeout, confine=True)
            probes, todo = [], [plan["module"]] if ok else []
            while todo:
                new = shell.probe(dir, todo, c["config"], self.build_timeout)
                probes += new
                seen = {p["module"] for p in probes}
                todo = sorted({i for p in new for i in p.get("imports", [])
                               if i.split(".")[0] in shell.MODULE_DIRS} - seen)
            if ok:
                exported, elog = shell.export_root(dir, plan["module"], term, out, self.build_timeout)
                if not exported:
                    raise ShellError(f"the link could not be exported:\n{elog[-2000:]}")
                # From here on nothing is read from the build: the judge and
                # the generator work in a tree that holds the specification
                # alone, and the contributed terms reach them as text.
                tdir = self._trusted(main, files)
                for path in (plan["challenge_path"], plan["comparator_path"]):
                    (tdir / path).parent.mkdir(parents=True, exist_ok=True)
                    (tdir / path).write_text(added[path])
                accepted, slog = shell.strong_check(tdir, plan["comparator_path"], paranoid,
                                                    export=out / "main.export")
                strong.update(ran=accepted is not None, accepted=accepted, log_tail=slog[-1500:])
                check = core({"op": "check_link", "config": c["config"], "root": root,
                              "revision": revision, "module": plan["module"], "probes": probes,
                              "bindings": plan["bindings"], "strong": accepted})
            else:
                check = {"ok": False, "code": "build_failed", "detail": log[-2000:]}
            if check["ok"] and entry:
                imports = sorted({i for p in probes for i in p.get("imports", [])
                                  if i.split(".")[0] not in shell.CONTRIBUTED} | {entry["module"]})
                program = self._program(out, tdir, imports, term, root, entry["run"], revision)
        finally:
            for d in (dir, out):
                shell.remove(d)
        result = {"root": root, "base": main, "revision": revision, "path": plan["path"],
                  "bindings": plan["bindings"], "strong": strong, "program": program, **check}
        if check["ok"]:
            record = {"root": root, "revision": revision, "bindings": plan["bindings"],
                      "commit": main, "toolchain": shell.toolchain(),
                      "checker": "lake comparator" + (" --paranoid" if paranoid else ""),
                      "config": plan["comparator_path"]}
            if program and program["ok"]:
                record["program"] = {k: program[k] for k in
                                     ("sha256", "c_sha256", "export_sha256", "run", "imports", "generator")}
            for path in check["records"]:
                added[path] = json.dumps(
                    record if path == f"verified/R{revision}.json" else {"covered_by": f"R{revision}"},
                    indent=2, sort_keys=True) + "\n"
            tree = self.hub.edit_tree(main, {p: t.encode() for p, t in added.items()}, [])
            commit = self.hub.commit_tree(tree, [main], f"Link R{revision}: {root}")
            if not self.hub.cas(self.main, commit, main):
                raise ShellError("main moved while linking; link again")
            result["commit"] = commit
        self.record("link", **result)
        return {**result, "text": plan["text"]}

    # ---- programs -------------------------------------------------------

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
            keep = self.state / "programs" / f"R{revision}"
            shell.remove(keep)
            keep.mkdir(parents=True)
            for name in ("program", "program.c", "report.json", "hints.json"):
                shutil.move(out / name, keep / name)
            program.update(imports=imports, path=str(keep / "program"))
        return program

    def program(self, revision: int) -> dict:
        """Build the program of link `revision` again, from `main` alone, and
        compare it with what the link recorded."""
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
            ok, log = shell.build(dir, [module], self.build_timeout, confine=True)
            if not ok:
                return {"ok": False, "reason": "the link does not build", "detail": log[-2000:]}
            ok, log = shell.export_root(dir, module, f"{module}.term", out, self.build_timeout)
            if not ok:
                return {"ok": False, "reason": "the link could not be exported", "detail": log[-2000:]}
            program = self._program(out, self._trusted(main, files), recorded["imports"],
                                    f"{module}.term", record["root"], recorded["run"], revision)
        finally:
            for d in (dir, out):
                shell.remove(d)
        if program["ok"]:
            program["same"] = {k: program[k] == recorded.get(k)
                               for k in ("export_sha256", "c_sha256", "sha256")}
        return program

    # ---- excision -------------------------------------------------------

    def excise(self, pr: int, reason: str) -> dict:
        """Remove a contribution and everything that imports it."""
        c = self.contributions()
        main = c["main"]
        reply = core({"op": "excise", "contributions": c["contributions"], "id": pr,
                      "base_files": c["files"]})
        tree = self.hub.edit_tree(main, {}, reply["paths"])
        commit = self.hub.commit_tree(tree, [main], f"Excise P{pr}: {reason}")
        if not self.hub.cas(self.main, commit, main):
            raise ShellError("main moved while excising; try again")
        self.record("excised", pr=pr, removed=reply["removed"], paths=reply["paths"],
                    reason=reason, base=main, commit=commit)
        return {**reply, "commit": commit}
