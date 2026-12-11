"""Command line: `python3 -m rave <command>`."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import blueprint
from .bot import Bot
from .remote import LedgerBranch, RemoteHub
from .shell import ShellError, core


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
        lines.append("refuted: " + ", ".join(s["refuted"]))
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

    p = sub.add_parser("selfcheck", help="run the core's checks on generated cases")
    p.add_argument("-n", type=int, default=2000)
    p.add_argument("--seed", type=int, default=1)
    p = bot_cmd("open", "hand out a pull request number")
    p.add_argument("--author", required=True)
    p = bot_cmd("submit", "gate a commit as a pull request, and merge it if accepted")
    p.add_argument("--pr", type=int, required=True)
    p.add_argument("--head", required=True)
    p.add_argument("--dry-run", action="store_true", help="gate only")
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

    a = ap.parse_args(argv)
    try:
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


def run(a: argparse.Namespace, bot: Bot) -> int:
    """Carry out a bot command and print its result."""
    if a.cmd == "open":
        out = {"pr": bot.open_pr(a.author)}
        text = str(out["pr"])
    elif a.cmd == "submit":
        if a.author:
            bot.open_pr(a.author, a.pr)
        out = bot.submit(a.pr, a.head, dry_run=a.dry_run)
        text = out["decision"] + (f": {out['code']} {out['detail']}" if out["decision"] == "refuse" else "")
        if out.get("commit"):
            text += f"\nmerged as {out['commit'][:12]}"
    elif a.cmd == "status":
        out = bot.status(a.level, again=a.again)
        text = show_status(out)
    elif a.cmd == "link":
        out = bot.link(a.root, a.level)
        text = out["text"] if out["ok"] else f"no link: {out.get('code', out.get('reason'))} {out.get('detail', '')}"
        text += show_program(out.get("program"))
    elif a.cmd == "blueprint":
        out = blueprint.state(bot, a.repository)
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
        return 0 if out["decision"] == "accept" else 1
    if a.cmd in ("link", "program"):
        return 0 if out["ok"] else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
