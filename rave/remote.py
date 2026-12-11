"""The bot where it does not keep the repository: in a CI job. The job has
a clone, and the repository everyone shares is a remote of it. Main is moved
there, by a push that succeeds only if main still is what the gate checked;
the ledger is kept there too, on a branch of its own that no contributor's
tree holds. Nothing here knows of a hosting service: it is git and a remote."""

import json
from pathlib import Path

from .shell import Hub, ShellError

#: What `--force-with-lease` expects of a ref that must not exist yet.
ABSENT = ""


class RemoteHub(Hub):
    """A clone whose branches follow a remote. Reading a branch fetches it,
    and `cas` moves it on the remote."""

    def __init__(self, path: Path | str, remote: str = "origin"):
        super().__init__(path)
        self.remote = remote

    def fetch(self, ref: str) -> bool:
        """Bring the local `ref` to where the remote has it. False if the
        remote has no such ref; the local one is then removed."""
        if self.remote_rev(ref) == ABSENT:
            self.git("update-ref", "-d", ref)
            return False
        self.git("fetch", "--quiet", "--no-tags", "--update-head-ok", self.remote, f"+{ref}:{ref}")
        return True

    def rev(self, name: str) -> str:
        if name.startswith("refs/heads/") and not self.fetch(name):
            raise ShellError(f"{self.remote} has no {name}")
        return super().rev(name)

    def cas(self, ref: str, new: str, old: str) -> bool:
        """Move `ref` on the remote to `new` only if it still is `old`
        there (`ABSENT`: only if it is not there). A push that fails for any
        other reason is an error, not a lost race.

        Which of the two a failed push was is read off the remote, not off
        the push's message: a remote refuses a push that lost a race in more
        than one way, depending on when it noticed."""
        r = self.git("push", "--porcelain", f"--force-with-lease={ref}:{old}", self.remote,
                     f"{new}:{ref}", check=False)
        there = new if r.returncode == 0 else self.remote_rev(ref)
        if there == new:
            self.git("update-ref", ref, new)
            return True
        if there != old:
            return False
        raise ShellError(f"git push {ref}: {(r.stderr.decode() or r.stdout.decode()).strip()}")

    def remote_rev(self, ref: str) -> str:
        """What the remote has at `ref` now; `ABSENT` if nothing."""
        r = self.git("ls-remote", self.remote, ref, check=False)
        if r.returncode != 0:
            raise ShellError(f"cannot reach {self.remote}: {r.stderr.decode().strip()}")
        lines = [l.split("\t") for l in r.stdout.decode().splitlines()]
        return next((sha for sha, name in lines if name == ref), ABSENT)


class LedgerBranch:
    """The ledger file of a bot's state directory, kept on a branch of the
    remote. `pull` before the bot works, `push` after. Entries another job
    added meanwhile stay, and this job's are put after them, with their
    numbers and links to the entry before recomputed."""

    FILE = "ledger.jsonl"

    def __init__(self, bot, ref: str = "refs/heads/rave-ledger"):
        self.bot, self.hub, self.ref = bot, bot.hub, ref
        self.tip, self.base = None, 0

    def pull(self) -> None:
        self.tip = Hub.rev(self.hub, self.ref) if self.hub.fetch(self.ref) else None
        data = self.hub.read(self.tip, self.FILE) if self.tip else b""
        self.bot.ledger_path.write_bytes(data)
        self.base = len(data.splitlines())

    def start(self) -> None:
        """`pull`, and note what an earlier job put on main and left no
        entry for: it was stopped, or failed, between its two pushes."""
        self.pull()
        self.bot.recover()

    def push(self, attempts: int = 20) -> None:
        for _ in range(attempts):
            data = self.bot.ledger_path.read_bytes() if self.bot.ledger_path.exists() else b""
            lines = data.splitlines()
            if len(lines) == self.base:
                return
            tree = self.hub.edit_tree(self.tip, {self.FILE: data}, [])
            commit = self.hub.commit_tree(tree, [self.tip] if self.tip else [],
                                          f"ledger: entries {self.base} to {len(lines) - 1}")
            if self.hub.cas(self.ref, commit, self.tip or ABSENT):
                self.tip, self.base = commit, len(lines)
                return
            ours = [json.loads(l) for l in lines[self.base:]]
            self.pull()
            for e in ours:
                self.bot.record(e["event"], **{k: v for k, v in e.items() if k not in ("seq", "prev", "event")})
        raise ShellError(f"the ledger could not be pushed to {self.ref} in {attempts} attempts")
