"""A toy project in a bare repository, a bot for it, and contributors who
offer commits."""

from __future__ import annotations

import hashlib
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from rave import shell  # noqa: E402
from rave.bot import Bot  # noqa: E402
from rave.shell import Hub  # noqa: E402

# What the tests build is written here. Where there is no sandbox they build it
# all the same, as a person may who says so.
if shell.no_sandbox():
    os.environ.setdefault(shell.UNCONFINED, "1")

TOY = Path(__file__).parent / "toy"


def make_project(dir: Path, source: Path = TOY, deps: Path | None = None) -> tuple[Hub, Bot]:
    """A bare repository holding the files under `source`, and a bot for it."""
    path = dir / "hub.git"
    subprocess.run(["git", "init", "--bare", "-q", "-b", "main", str(path)], check=True)
    hub = Hub(path)
    files = {str(f.relative_to(source)): f.read_bytes() for f in sorted(source.rglob("*")) if f.is_file()}
    start = hub.commit_tree(hub.edit_tree(None, files, []), [], "project")
    hub.git("update-ref", "refs/heads/main", start)
    return hub, Bot(path, dir / "state", deps=deps)


def offer(hub: Hub, base: str | None, add: dict[str, str] | None = None,
          remove: list[str] | None = None, modes: dict[str, str] | None = None) -> str:
    """A contributor's commit on top of `base`."""
    tree = hub.edit_tree(base, {p: t.encode() for p, t in (add or {}).items()}, remove or [], modes)
    return hub.commit_tree(tree, [base] if base else [], "offer")


def chain_ok(ledger_path: Path) -> bool:
    lines = ledger_path.read_bytes().splitlines()
    import json
    return all(json.loads(l)["prev"] == (hashlib.sha256(lines[i - 1]).hexdigest() if i else "")
               and json.loads(l)["seq"] == i for i, l in enumerate(lines))


class ProjectCase(unittest.TestCase):
    """One project per test class."""

    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.hub, cls.bot = make_project(Path(cls._tmp.name))
        cls.prepare()

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    @classmethod
    def prepare(cls):
        pass

    @classmethod
    def main(cls) -> str:
        return cls.hub.rev("refs/heads/main")

    @classmethod
    def merge(cls, author: str, files, **refs) -> int:
        """Open a pull request, offer `files(n)` on main, and expect a merge."""
        n = cls.bot.open_pr(author)
        r = cls.bot.submit(n, offer(cls.hub, cls.main(), files(n)))
        assert r["decision"] == "accept", r
        return n
