"""For a contributor, in a clone of a project: see what is open, say that
you are working on something, check your files as the gate will, and send
them. None of it is trusted by the project: the gate on the project's side
decides. The clone's branches, index and checked-out files are left alone
but for the starting files `claim` writes; what is kept is under the
clone's `.git/rave` and in refs under `refs/rave/`."""

from __future__ import annotations

import json
import re
import secrets
import shutil
import subprocess
import time
from pathlib import Path

from . import blueprint, shell
from .bot import Bot
from .shell import Hub, ShellError

MAIN = "refs/rave/main"
STATE = "refs/rave/state"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")

FILL = """module
public import {module}

public section
namespace Contrib.P{n}

/-- A solution of `{iface}` is a term of its type, named `term`. -/
def term : {iface} := sorry

end Contrib.P{n}
"""

PLAN = """module
public import {module}
{imports}

public section
namespace Contrib.P{n}

/-- A solution of `{iface}` from what the arguments ask for. Each argument is
used only through what its interface says. -/
def term {args} : {iface} := sorry

end Contrib.P{n}
"""

IFACE = """module
namespace Iface.P{n}

/-- Say what this asks for. Whoever solves it reads this file and nothing
of the plan that uses it. -/
@[expose] public def {name} : Type := sorry

end Iface.P{n}
"""


class Clone:
    def __init__(self, dir: Path | str = ".", project: str | None = None, to: str = "origin",
                 deps: Path | str | None = None, branch: str = "main"):
        """`project` is the remote the project is read from (`upstream` if
        the clone has one, else `origin`); `to` is the remote the
        contributor's own branches are pushed to."""
        top = subprocess.run(["git", "-C", str(dir), "rev-parse", "--show-toplevel"], capture_output=True)
        if top.returncode != 0:
            raise ShellError(f"{dir} is not in a clone of a project")
        self.dir = Path(top.stdout.decode().strip())
        self.hub = Hub(self.dir)
        remotes = self.hub.out("remote").split()
        self.project = project or ("upstream" if "upstream" in remotes else "origin")
        self.unread: str | None = None       # why the state last read has no claims, if known
        self.asof: tuple[str, str] | None = None   # its claims are the page's, of this time, and why
        self.to = to
        self.branch = branch
        self.private = (self.dir / self.hub.out("rev-parse", "--git-common-dir")).resolve() / "rave"
        self.private.mkdir(parents=True, exist_ok=True)
        if deps is None and (self.dir / ".lake" / "packages").is_dir() and not shell.no_sandbox():
            deps = self.dir / ".lake" / "packages"
        self.deps = deps

    # ---- the project as the remote has it -------------------------------

    def main(self) -> str:
        r = self.hub.git("fetch", "--quiet", "--no-tags", self.project,
                         f"+refs/heads/{self.branch}:{MAIN}", check=False)
        if r.returncode != 0:
            raise ShellError(f"cannot read {self.branch} of {self.project}: {r.stderr.decode().strip()}")
        return self.hub.rev(MAIN)

    def bot(self) -> Bot:
        self.main()
        return Bot(self.hub, self.private, main=MAIN, deps=self.deps)

    def state(self, fresh: bool = False) -> dict:
        """The project's state: as published on the remote if it is there
        and is of the remote's main; else worked out here, which builds main.
        Either way with the claims as the pull requests have them now: the
        published state is only as fresh as the last job that wrote it, and
        a claim opened since is on a pull request and not yet on the page."""
        main = self.main()
        project = self.repository(self.project)
        pulls, why = read_pulls(project)
        self.unread = self.asof = None
        if not fresh:
            r = self.hub.git("fetch", "--quiet", "--no-tags", self.project,
                             f"+refs/heads/rave-state:{STATE}", check=False)
            if r.returncode == 0:
                try:
                    s = json.loads(self.hub.read(self.hub.rev(STATE), "state.json"))
                    if s.get("schema") == blueprint.SCHEMA and s.get("main") == main:
                        if pulls is not None:
                            try:
                                return blueprint.refresh(s, pulls)
                            except ShellError as e:        # rave not built here: the page as it is
                                why = str(e)
                        if s.get("claims") is None:
                            self.unread = f"the project's own job could not read its pull requests, and here: {why}"
                        else:
                            self.asof = (self.hub.out("log", "-1", "--format=%cI", STATE, check=False), why)
                        return s
                except (ValueError, ShellError):
                    pass
        # Worked out here, the claims have to be read here too: they are on
        # the project's pull requests, and nowhere in the repository.
        self.unread = why
        return blueprint.state(self.bot(), project, pulls)

    def repository(self, remote: str) -> str | None:
        """owner/name of a remote on a hosting service, read off its address."""
        url = self.hub.out("config", "--get", f"remote.{remote}.url", check=False)
        m = re.search(r"([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(\.git)?/?$", url)
        return f"{m[1]}/{m[2]}" if m and re.match(r"[a-z+]+://|[^/]+@[^/]+:", url) else None

    def _commit(self, tree: str, parents: list[str], message: str) -> str:
        """A commit of the contributor's own (the hub's are the bot's)."""
        args = ["commit-tree", tree, "-m", message]
        for p in parents:
            args += ["-p", p]
        r = self.hub.git(*args, check=False)
        if r.returncode != 0:
            raise ShellError(f"git cannot commit: {r.stderr.decode().strip()}")
        return r.stdout.decode().strip()

    # ---- claims ---------------------------------------------------------

    def _claims(self) -> dict:
        path = self.private / "claims.json"
        return json.loads(path.read_text()) if path.is_file() else {}

    def _note(self, n: int, **fields) -> None:
        held = self._claims()
        held[str(n)] = {**held.get(str(n), {}), **fields}
        (self.private / "claims.json").write_text(json.dumps(held, indent=1, sort_keys=True))

    def claim(self, iface: str, needs: list[str] = (), pr: int | None = None) -> dict:
        """Say that `iface` is being worked on: a draft pull request with
        the line that claims it, whose number is the contribution's. Then
        the files to start from, where there are none. With `pr`, a pull
        request opened by other means is used as it is."""
        if not NAME.fullmatch(iface):
            raise ShellError(f"not an interface's name: {iface}")
        for name in needs:
            if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
                raise ShellError(f"a new interface is named like a type, in one word: {name}")
        s = self.state()
        found = next((i for i in s["interfaces"] if i["name"] == iface), None)
        if found is None:
            raise ShellError(f"the project has no interface {iface}")
        notes = []
        if found["state"] != "open":
            notes.append(f"{iface} is {blueprint.SHOWN[found['state']][1]}, not open; a second solution is still a contribution")
        standing = [c for c in found.get("claims", []) if not c["expired"] and c["pr"] != pr]
        if standing:
            notes.append("already claimed by " + ", ".join(f"#{c['pr']} {c['author']}" for c in standing)
                         + "; a claim blocks nobody")
        branch = None
        if pr is None:
            main = self.hub.rev(MAIN)
            branch = f"rave-{iface.split('.')[-1]}-{secrets.token_hex(3)}"
            commit = self._commit(self.hub.out("rev-parse", f"{main}^{{tree}}"), [main], f"Claim {iface}")
            r = self.hub.git("push", "--quiet", self.to, f"{commit}:refs/heads/{branch}", check=False)
            if r.returncode != 0:
                raise ShellError(f"cannot push to {self.to}: {r.stderr.decode().strip()}")
            pr = self._open(iface, branch)
            # Two who looked at the same moment both saw it free. Look once more, now
            # that this claim is there to be seen by the other.
            pulls, _ = read_pulls(self.repository(self.project))
            seen = {c["pr"] for c in standing} | {pr}
            also = [c for c in blueprint.claims(pulls or [], [iface], time.time(), s["claim_ttl_hours"])
                    if not c["expired"] and c["pr"] not in seen]
            if also:
                notes.append("claimed at the same moment by " + ", ".join(f"#{c['pr']} {c['author']}" for c in also)
                             + "; the lower number was first")
        self._note(pr, interface=iface, **({"branch": branch, "to": self.to} if branch else {}))
        written = self.start(pr, iface, found.get("path") or blueprint.path_of(iface), list(needs))
        return {"pr": pr, "interface": iface, "branch": branch, "written": written, "notes": notes}

    def _open(self, iface: str, branch: str) -> int:
        project, mine = self.repository(self.project), self.repository(self.to)
        if not project or not mine:
            raise ShellError("the remotes are not on a hosting service this can open a pull request on; "
                             f"open a draft one from {branch} with the line `Claims: {iface}`, "
                             "and give its number with --pr")
        r = gh("api", "-X", "POST", f"repos/{project}/pulls", "-f", f"title=Claim {iface}",
               "-f", f"head={mine.split('/')[0]}:{branch}", "-f", f"base={self.branch}",
               "-f", f"body=Claims: {iface}", "-F", "draft=true", "--jq", ".number")
        if r.returncode != 0 or not r.stdout.decode().strip().isdigit():
            raise ShellError(f"the branch {branch} is pushed, but no pull request was opened: "
                             f"{(r.stderr.decode() or r.stdout.decode()).strip()}")
        return int(r.stdout.decode())

    def start(self, n: int, iface: str, path: str, needs: list[str]) -> list[str]:
        """Files to start from, written only where there is none."""
        module = path[:-len(".lean")].replace("/", ".")
        files = {f"Iface/P{n}/{name}.lean": IFACE.format(n=n, name=name) for name in needs}
        if needs:
            files[f"Contrib/P{n}.lean"] = PLAN.format(
                n=n, iface=iface, module=module,
                imports="\n".join(f"public import Iface.P{n}.{name}" for name in needs),
                args=" ".join(f"({name[0].lower() + name[1:]} : Iface.P{n}.{name})" for name in needs))
        else:
            files[f"Contrib/P{n}.lean"] = FILL.format(n=n, iface=iface, module=module)
        written = []
        for rel, text in files.items():
            if not (self.dir / rel).exists():
                (self.dir / rel).parent.mkdir(parents=True, exist_ok=True)
                (self.dir / rel).write_text(text)
                written.append(rel)
        return written

    # ---- a contribution's files -----------------------------------------

    def numbers(self) -> list[int]:
        """The contributions in the checked-out files that main does not have."""
        on_main = set(self.hub.files(self.hub.rev(MAIN)))
        found = []
        for p in sorted((self.dir / "Contrib").glob("P*.lean")):
            if re.fullmatch(r"P[1-9][0-9]*", p.stem) and f"Contrib/{p.name}" not in on_main:
                found.append(int(p.stem[1:]))
        return sorted(found)

    def which(self, pr: int | None) -> int:
        self.main()
        if pr is not None:
            return pr
        found = self.numbers()
        if len(found) != 1:
            raise ShellError(("no file Contrib/P<n>.lean here that main does not have" if not found else
                              "several contributions here (" + ", ".join(f"P{n}" for n in found) + ")")
                             + "; say which with --pr")
        return found[0]

    def files(self, n: int) -> dict[str, bytes]:
        """What pull request `n` may add, as checked out: its contribution,
        its interfaces and its library files."""
        paths = [self.dir / "Contrib" / f"P{n}.lean"]
        for d in ("Iface", "Lib"):
            paths += sorted(p for p in (self.dir / d / f"P{n}").rglob("*") if p.is_file())
        return {str(p.relative_to(self.dir)): p.read_bytes() for p in paths if p.is_file()}

    def check(self, pr: int | None = None) -> dict:
        """The gate, on these files added to the project's main. Nothing is
        sent anywhere."""
        n = self.which(pr)
        files = self.files(n)
        if f"Contrib/P{n}.lean" not in files:
            raise ShellError(f"no file Contrib/P{n}.lean")
        bot = self.bot()
        main = self.hub.rev(MAIN)
        head = self._commit(self.hub.edit_tree(main, files, []), [main], f"P{n}")
        return {**bot.submit(n, head, dry_run=True), "files": sorted(files)}

    def send(self, pr: int | None = None, branch: str | None = None, unchecked: bool = False) -> dict:
        """Check, and if the gate would accept, push the files to the pull
        request's branch and mark it ready for review, which is when the
        project's gate looks at it."""
        n = self.which(pr)
        result = {"pr": n, "decision": "unchecked"} if unchecked else self.check(n)
        if result["decision"] not in ("accept", "unchecked"):
            return {**result, "sent": False}
        held = self._claims().get(str(n), {})
        branch, to = branch or held.get("branch"), held.get("to", self.to)
        if not branch:
            raise ShellError(f"which branch is pull request {n} from? Say so with --branch")
        there = [l.split("\t")[0] for l in self.hub.out("ls-remote", to, f"refs/heads/{branch}").splitlines()]
        if not there:
            raise ShellError(f"{to} has no branch {branch}")
        self.hub.git("fetch", "--quiet", "--no-tags", to, f"+refs/heads/{branch}:refs/rave/branch")
        tip, files = there[0], self.files(n)
        tree = self.hub.edit_tree(tip, files, [])
        if tree == self.hub.out("rev-parse", f"{tip}^{{tree}}"):
            commit = tip
        else:
            what = (result.get("manifest") or {}).get("provides") or held.get("interface") or "a contribution"
            commit = self._commit(tree, [tip], f"P{n}: {what}")
            r = self.hub.git("push", "--quiet", to, f"{commit}:refs/heads/{branch}", check=False)
            if r.returncode != 0:
                raise ShellError(f"cannot push to {to}: {r.stderr.decode().strip()}")
        project = self.repository(self.project)
        if project is None:
            why = f"the remote {self.project} is not at a hosting service this command knows"
        else:
            r = gh("pr", "ready", str(n), "--repo", project)
            why = None if r.returncode == 0 else said(r) or f"`gh pr ready` ended with {r.returncode}"
        return {**result, "sent": True, "commit": commit, "branch": branch, "ready": why is None,
                **({} if why is None else {"ready_error": why})}


def gh(*args: str) -> subprocess.CompletedProcess:
    if shutil.which("gh") is None:
        return subprocess.CompletedProcess(args, 127, b"", b"the command `gh` is not installed")
    return subprocess.run(["gh", *args], capture_output=True)


def said(r: subprocess.CompletedProcess) -> str:
    """What a command that failed said, on one line."""
    text = (r.stderr or r.stdout or b"").decode(errors="replace")
    return " ".join(text.split())[-500:]


PULL = ".[] | {number, draft, title, body, user: .user.login, updated_at, state} | tojson"


def read_pulls(project: str | None) -> tuple[list[dict] | None, str | None]:
    """The project's pull requests as its own job reads them: the open ones,
    and the hundred closed last. Or none, and why not."""
    if project is None:
        return None, "the project's remote is not at a hosting service this command knows"
    pulls = []
    for args in (["--paginate", f"repos/{project}/pulls?state=open&per_page=100"],
                 [f"repos/{project}/pulls?state=closed&sort=updated&direction=desc&per_page=100"]):
        r = gh("api", *args, "--jq", PULL)
        if r.returncode != 0:
            return None, f"`gh` could not list the pull requests of {project}: " + (said(r) or str(r.returncode))
        try:
            pulls += [json.loads(l) for l in r.stdout.decode().splitlines() if l.strip()]
        except ValueError:
            return None, f"`gh` listed the pull requests of {project} in a form that cannot be read"
    return pulls, None


def show_work(s: dict, unread: str | None = None, asof: tuple[str, str] | None = None,
              mine: frozenset[int] = frozenset()) -> str:
    by_name = {i["name"]: i for i in s["interfaces"]}
    by_id = {k["id"]: k for k in s["contributions"]}
    lines = [f"main {s['main'][:12]}: {len(s['work'])} open"]
    for name in s["work"]:
        i = by_name[name]
        lines.append(f"\n{name}" + ("  (root)" if i["root"] else ""))
        if i["doc"]:
            lines.append(f"  {i['doc']}")
        lines.append(f"  declared in {i['path']}")
        plans = [f"P{n}" + (" (dead)" if by_id[n]["dead"] else "") for n in i["plans"]]
        if plans:
            lines.append("  plans so far: " + ", ".join(plans))
        for c in i.get("claims", []):
            lines.append(f"  claimed by #{c['pr']} {c['author']}" + (" (lapsed)" if c["expired"] else "")
                         + (" (yours)" if c["pr"] in mine else ""))
    # A claim of this clone's on an interface someone else has settled since: the
    # interface is off the list above, so say it here.
    for c in s.get("claims") or []:
        if c.get("settled") and c["pr"] in mine:
            by = f" (by #{c['settled']['by']})" if c["settled"].get("by") else ""
            lines.append(f"\nYour claim #{c['pr']} on {c['interface']}: it is {c['settled']['state']} now{by}. "
                         "Close the pull request to drop the claim, or send a second solution.")
    if asof:
        lines.append(f"\nCLAIMS ARE AS THE PROJECT'S PAGE HAD THEM at {asof[0]}: {asof[1]}.\n"
                     "A claim opened since then is not shown. Claims are the project's open draft pull "
                     "requests with a line\n`Claims: <interface>`.")
    if s.get("claims") is None:
        lines.append("\nCLAIMS WERE NOT READ" + (f": {unread}" if unread else "") + ".\nAn interface above may "
                     "be claimed already. Claims are the project's open draft pull requests with a line\n"
                     "`Claims: <interface>`; the project's page on its branch rave-state lists them.")
    return "\n".join(lines)


def show_claim(r: dict) -> str:
    n = r["pr"]
    lines = [f"pull request {n} claims {r['interface']}" + (f" (branch {r['branch']})" if r["branch"] else "")]
    lines += [f"note: {x}" for x in r["notes"]]
    lines += [f"wrote {p}" for p in r["written"]]
    lines += [f"Your contribution is Contrib/P{n}.lean, with `term` of the interface's type.",
              "`rave check` runs the gate on it here; `rave send` pushes it and asks the project's gate."]
    return "\n".join(lines)


def show_check(r: dict) -> str:
    lines = [f"P{r['pr']}: {r['decision']}" + (f"  {r.get('code', '')}" if r["decision"] != "accept" else "")]
    if r.get("detail"):
        lines.append(f"  {r['detail']}")
    m = r.get("manifest")
    if m:
        lines.append(f"  provides {m['provides']}" + (f"  from {', '.join(m['requires'])}" if m["requires"] else ""))
    if r.get("ifaces"):
        lines.append("  new interfaces: " + ", ".join(r["ifaces"]))
    build = r.get("build") or {}
    if "confined" in build:
        lines.append("  built in the sandbox" if build["confined"] else
                     "  BUILT UNCONFINED: what was built, merged files included, ran with your account's access")
    if build.get("log_tail"):
        if build.get("errors"):
            lines += ["", "The first errors of the build:", ""] + [e + "\n" for e in build["errors"]]
            lines.append("The end of the build's log:")
        lines.append(build["log_tail"])
        if build.get("log_file"):
            lines.append(f"\nThe whole log: {build['log_file']}")
    if "sent" in r:
        if not r["sent"]:
            lines.append("not sent")
        else:
            lines.append(f"pushed to {r['branch']}")
            if r["ready"]:
                lines.append("marked ready for review: the project's gate decides now")
            else:
                lines.append(f"NOT marked ready for review: {r.get('ready_error') or 'no reason given'}")
                lines.append("The project's gate has NOT been asked yet: it reads a pull request once it is "
                             "ready for review. Mark it ready on its page.")
    return "\n".join(lines)
