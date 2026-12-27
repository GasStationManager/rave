"""Command line: `python3 -m rave <command>`."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

from . import blueprint, contribute, worker
from .bot import Bot
from .remote import LedgerBranch, RemoteHub
from .shell import ShellError, core
from . import __version__


def show_status(s: dict) -> str:
    by_id = {c["id"]: c for c in s["contributions"]}
    lines = [f"main {s['main'][:12]}  level {s['level']}"]
    if s["alarm"]:
        lines.append("ALARM: False is derivable from the merged contributions")
    for r in s["roots"]:
        lines.append(f"root {r}: {'solved' if r in s['solved_roots'] else 'open'}")
    lines.append("solved:")
    for w in s["witnesses"]:
        needs = by_id[w["contrib"]]["requires"]
        lines.append(f"  {w['iface']}  by P{w['contrib']}" + (f"  from {', '.join(needs)}" if needs else ""))
    lines.append("open (work list):")
    lines += [f"  {i}" for i in s["open"]] or ["  (none)"]
    if s["refuted"]:
        how = lambda i: [f"P{n}" for n in s["refutations"].get(i, [])]
        lines.append("refuted: " + ", ".join(
            i + (f" (by {how(i)[0]}" + (f" through {', '.join(how(i)[1:])}" if how(i)[1:] else "") + ")" if how(i) else "")
            for i in s["refuted"]))
    if s["dead"]:
        lines.append("dead plans: " + ", ".join(f"P{d}" for d in s["dead"]))
    if s["broken"]["modules"]:
        lines.append("broken (does not build, not counted): " + ", ".join(f"P{n}" for n in s["broken"]["removed"]))
        lines += [f"  {m}" for m in s["broken"]["modules"]]
    return "\n".join(lines)


def show_program(p: dict | None) -> str:
    if p is None:
        return ""
    if not p["ok"]:
        return f"\nno program: {p['reason']} {p.get('detail', '')}"
    text = f"\nprogram {p['path']}\n  sha256 {p['sha256']}\n  from export {p['export_sha256']}"
    if p["not_compiled"]:
        text += f"\n  {len(p['not_compiled'])} definitions have no code (see report.json)"
    for what, same in p.get("same", {}).items():
        text += f"\n  {what}: {'as recorded' if same else 'DIFFERS from the record'}"
    return text


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="rave")
    ap.add_argument("--version", action="version", version=f"rave {__version__}")
    sub = ap.add_subparsers(dest="cmd", required=True)

    def bot_cmd(name: str, help: str) -> argparse.ArgumentParser:
        p = sub.add_parser(name, help=help)
        p.add_argument("--hub", required=True, help="the shared repository")
        p.add_argument("--state", required=True, help="the bot's directory (ledger, builds)")
        p.add_argument("--deps", help="the project's dependencies, prepared: a directory "
                                      "used as .lake/packages (needs bwrap)")
        p.add_argument("--json", action="store_true")
        p.add_argument("--remote", help="--hub is a clone, and this remote of it is the shared "
                                        "repository: main is moved there, and the ledger is kept "
                                        "there on a branch (for a CI job)")
        p.add_argument("--ledger-branch", default="rave-ledger")
        p.add_argument("--written", help="write the ledger entries this run made to this file, "
                                         "for whoever tells the people they concern")
        return p

    p = sub.add_parser("init", help="write the files a new project starts from")
    p.add_argument("dir", nargs="?", default=".")
    p.add_argument("--name", help="the project's name (default: the directory's)")
    p.add_argument("--root", default="Example", help="the first root, Spec.<ROOT> (default: Example)")
    p = sub.add_parser("selfcheck", help="run the core's checks on generated cases")
    p.add_argument("-n", type=int, default=2000)
    p.add_argument("--seed", type=int, default=1)
    p = bot_cmd("open", "hand out a pull request number")
    p.add_argument("--author", required=True)
    p = bot_cmd("submit", "gate a commit as a pull request, and merge it if accepted")
    p.add_argument("--pr", type=int, required=True)
    p.add_argument("--head", required=True)
    p.add_argument("--dry-run", action="store_true", help="gate only")
    p.add_argument("--since", metavar="TIME", help="the time of the event that asks for this; if the ledger "
                                                   "has this commit merged, or judged on this main after "
                                                   "that time, nothing is done")
    p.add_argument("--merge-facts", metavar="CMD",
                   help="for a project that holds merges ([merge] in rave.toml): a command that prints what the "
                        "hosting service has for the pull request RAVE_PR at the commit RAVE_HEAD, as JSON "
                        '{"checks": [{"name", "status", "conclusion"}, ...oldest first], "labels": [...]}')
    p.add_argument("--resume", action="store_true",
                   help="for an event that may have lifted a hold and changes nothing else: do nothing if this "
                        "commit is merged or was refused")
    p.add_argument("--past-holds", action="store_true", help="a maintainer's word: merge what the gate accepts, held or not")
    p.add_argument("--author", help="whose pull request it is, where the hosting service "
                                    "hands out the numbers")
    p = bot_cmd("status", "what is solved, open, refuted")
    p.add_argument("--level", choices=["compiled", "verified"], default="compiled")
    p.add_argument("--again", action="store_true", help="first try once more to build what did not build")
    p = bot_cmd("link", "assemble a root and check the result")
    p.add_argument("--root", required=True)
    p.add_argument("--level", choices=["compiled", "verified"], default="compiled")
    p = bot_cmd("program", "build a link's program again from main, and compare")
    p.add_argument("--revision", type=int, required=True)
    p = bot_cmd("excise", "remove a contribution and what imports it")
    which = p.add_mutually_exclusive_group(required=True)
    which.add_argument("--pr", type=int)
    which.add_argument("--broken", action="store_true", help="every pull request with a file that does not build")
    p.add_argument("--reason", required=True)
    p = bot_cmd("blueprint", "the state of the project as data and as a page")
    p.add_argument("--out", help="write state.json, README.md and index.html to this directory")
    p.add_argument("--publish", action="store_true", help="put them on a branch of the repository")
    p.add_argument("--state-branch", default="rave-state")
    p.add_argument("--repository", help="owner/name on GitHub, for links to files and pull requests")
    p.add_argument("--pulls", help="the open pull requests and those closed lately, one JSON object a line "
                                   "(number, title, body, user, draft, updated_at, state): claims are read "
                                   "from the open ones, and from all who looked for a refutation")

    def clone_cmd(name: str, help: str) -> argparse.ArgumentParser:
        p = sub.add_parser(name, help=help)
        p.add_argument("-C", dest="dir", default=".", help="a clone of the project (default: here)")
        p.add_argument("--project", help="the remote the project is read from (default: upstream if "
                                         "there is one, else origin)")
        p.add_argument("--to", default="origin", help="the remote your branches are pushed to")
        p.add_argument("--deps", help="the project's dependencies, prepared (default: the clone's "
                                      ".lake/packages, if it has one)")
        p.add_argument("--json", action="store_true")
        return p

    p = clone_cmd("work", "for a contributor: what is open in the project")
    p.add_argument("--fresh", action="store_true", help="work it out here instead of reading what the project published")
    p = clone_cmd("claim", "for a contributor: say that you are working on an interface (a draft pull "
                           "request), and get the files to start from")
    p.add_argument("interface")
    p.add_argument("--needs", nargs="+", default=[], metavar="NAME",
                   help="start a plan: new interfaces the solution will take as arguments")
    p.add_argument("--pr", type=int, help="a pull request you opened yourself, instead of opening one")
    p = clone_cmd("check", "for a contributor: run the gate here on your contribution's files")
    p.add_argument("--pr", type=int, help="which contribution (default: the one here that main does not have)")
    p = clone_cmd("send", "for a contributor: check, push the files to the pull request and mark it ready for review")
    p.add_argument("--pr", type=int)
    p.add_argument("--branch", help="the pull request's branch, if it was not opened by `claim`")
    p.add_argument("--unchecked", action="store_true", help="send without running the gate here")
    p = clone_cmd("worker", "for a contributor or a maintainer: let an agent of yours take work off the "
                            "project's list: claim, write, check here, send")
    p.add_argument("--agent", required=True, metavar="CMD",
                   help="the agent, as a shell command run in the clone; {task} is the file with its task "
                        "(also $RAVE_TASK). Give it no more access than the clone: the task quotes files "
                        "other contributors wrote. It does not see this command's environment, only PATH, HOME, "
                        "the locale, TERM, TMPDIR, where Lean is, RAVE_* and what --agent-env names")
    p.add_argument("--agent-env", action="append", default=[], metavar="NAME",
                   help="give the agent this variable of the environment too, by its name; may be given more than "
                        "once. The key to the agent's model is passed this way, and a proxy's address. GH_TOKEN and "
                        "GITHUB_TOKEN are not passed unless named, and need not be: claiming and sending are done "
                        "outside the agent")
    p.add_argument("--task", action="append", choices=worker.TASKS, metavar="TASK",
                   help="fill (default), plan or refute; given more than once, the next is tried under "
                        "the same claim when the one before came to nothing")
    p.add_argument("--only", nargs="+", default=[], metavar="INTERFACE", help="take only these")
    p.add_argument("--attention", action="store_true",
                   help="take only what the state says needs a second look (claims dropped on it)")
    p.add_argument("--max", type=int, default=1, help="how many interfaces to take (default 1)")
    p.add_argument("--rounds", type=int, default=2,
                   help="how often the agent is run on one task, told what the gate here said (default 2)")
    p.add_argument("--timeout", type=float, default=3600, help="seconds one run of the agent may take")
    p.add_argument("--wait", type=float, default=0, metavar="SECONDS",
                   help="when nothing is to be taken, look again after this long instead of stopping")

    a = ap.parse_args(argv)
    try:
        if a.cmd in ("work", "claim", "check", "send", "worker"):
            return contributor(a)
        if a.cmd == "init":
            from . import init as scaffold
            for path in scaffold.init(a.dir, a.name, a.root):
                print(f"wrote {path}")
            print(scaffold.NEXT.format(root=a.root))
            return 0
        if a.cmd == "selfcheck":
            r = core({"op": "selfcheck", "n": a.n, "seed": a.seed})
            for name, k in sorted(r["counts"].items()):
                print(f"{k:8d}  {name}")
            print("failures:", r["failures"] or "none")
            return 0 if r["ok"] else 1
        bot = Bot(RemoteHub(a.hub, a.remote) if a.remote else a.hub, a.state, deps=a.deps)
        kept = LedgerBranch(bot, f"refs/heads/{a.ledger_branch}") if a.remote else None
        if kept:
            kept.start()
        try:
            return run(a, bot)
        finally:
            if a.written:
                # One file for all the commands of a job.
                before = json.loads(Path(a.written).read_text()) if Path(a.written).is_file() else []
                Path(a.written).write_text(json.dumps(before + bot.written, sort_keys=True))
            if kept:
                kept.push()
    except ShellError as e:
        print(f"rave: {e}", file=sys.stderr)
        return 2


def contributor(a: argparse.Namespace) -> int:
    """A contributor's command, in a clone of the project."""
    clone = contribute.Clone(a.dir, a.project, a.to, a.deps)
    if a.cmd == "work":
        out, ok = clone.state(a.fresh), True
        text = contribute.show_work(out, clone.unread, clone.asof, frozenset(int(n) for n in clone._claims()))
    elif a.cmd == "claim":
        out, ok = clone.claim(a.interface, a.needs, a.pr), True
        text = contribute.show_claim(out)
    elif a.cmd == "worker":
        out = worker.run(clone, a.agent, a.task or ["fill"], a.only, a.attention, a.max, a.rounds, a.timeout,
                         a.wait, log=lambda line: print(line, file=sys.stderr, flush=True), pass_env=a.agent_env)
        ok, text = bool(out) and all(d["outcome"] == "sent" and d["ready"] for d in out), worker.show(out)
    elif a.cmd == "check":
        out = clone.check(a.pr)
        ok, text = out["decision"] == "accept", contribute.show_check(out)
    else:
        out = clone.send(a.pr, a.branch, a.unchecked)
        ok, text = out["sent"] and out["ready"], contribute.show_check(out)
    print(json.dumps(out, sort_keys=True) if a.json else text)
    return 0 if ok else 1


def merge_facts(cmd: str, pr: int, head: str) -> dict:
    """Run the command that reads the hosting service, and take its answer."""
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=300,
                       env={**os.environ, "RAVE_PR": str(pr), "RAVE_HEAD": head})
    if r.returncode != 0:
        raise ShellError(f"the command that reads checks and labels failed ({r.returncode}): {r.stderr.strip()[-500:]}")
    try:
        facts = json.loads(r.stdout)
        return {"checks": list(facts.get("checks", [])), "labels": list(facts.get("labels", []))}
    except (ValueError, AttributeError, TypeError) as e:
        raise ShellError(f"the command that reads checks and labels did not print what was asked: {e}")


def hold_text(r: dict) -> str:
    """One reason for a hold, in words."""
    return {"check_missing": "the check `{check}` has not run for this commit",
            "check_running": "the check `{check}` is still running",
            "check_failed": "the check `{check}` did not succeed ({conclusion})",
            "label": "the label `{label}` holds it",
            "unread": "the checks and labels could not be read"}.get(r.get("code"), "{code}").format(**r)


def run(a: argparse.Namespace, bot: Bot) -> int:
    """Carry out a bot command and print its result."""
    if a.cmd == "open":
        out = {"pr": bot.open_pr(a.author)}
        text = str(out["pr"])
    elif a.cmd == "submit":
        if a.author:
            bot.open_pr(a.author, a.pr)
        if a.merge_facts:
            bot.merge_facts = lambda pr, head: merge_facts(a.merge_facts, pr, head)
        out = bot.submit(a.pr, a.head, dry_run=a.dry_run, since=a.since, resume=a.resume, past_holds=a.past_holds)
        text = out["decision"] + (f": {out['code']} {out['detail']}" if out["decision"] == "refuse" else "")
        if out["decision"] == "held":
            text = "accepted, and held: " + "; ".join(hold_text(r) for r in out["reasons"])
        if out["decision"] == "idle":
            text = "merged or refused already, and nothing that could change that: nothing done"
        if out["decision"] == "answered":
            text = f"answered already by ledger entry {out['by']} ({out['was']}): nothing done"
        if out.get("commit"):
            text += f"\nmerged as {out['commit'][:12]}"
    elif a.cmd == "status":
        out = bot.status(a.level, again=a.again)
        text = show_status(out)
    elif a.cmd == "link":
        out = bot.link(a.root, a.level)
        text = out["text"] if out["ok"] else f"no link: {out.get('code', out.get('reason'))} {out.get('detail', '')}"
        if not out["ok"] and (out.get("strong") or {}).get("log_tail"):
            # A judge that says no says why in its log, and nowhere else.
            text += "\n\nThe end of the strong check's log:\n\n" + out["strong"]["log_tail"].rstrip() + "\n"
        text += show_program(out.get("program"))
    elif a.cmd == "blueprint":
        pulls = None
        if a.pulls:
            pulls = [json.loads(l) for l in Path(a.pulls).read_text().splitlines() if l.strip()]
        out = blueprint.state(bot, a.repository, pulls)
        if a.publish:
            blueprint.note_claims(bot, out)
        text = blueprint.markdown(out)
        if a.out:
            blueprint.write(out, Path(a.out))
        if a.publish:
            commit = blueprint.publish(bot.hub, out, f"refs/heads/{a.state_branch}")
            text = (f"state of {out['main'][:12]} put on {a.state_branch}" if commit
                    else f"{a.state_branch} is up to date") + "\n\n" + text
    elif a.cmd == "program":
        out = bot.program(a.revision)
        text = show_program(out).strip()
    else:
        out = bot.excise(None if a.broken else a.pr, a.reason)
        text = "removed: " + (", ".join(f"P{i}" for i in out["removed"]) or "nothing")
    print(json.dumps(out, indent=2) if a.json else text)
    if a.cmd == "submit":
        return 0 if out["decision"] in ("accept", "answered", "held", "idle") else 1
    if a.cmd in ("link", "program"):
        return 0 if out["ok"] else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
