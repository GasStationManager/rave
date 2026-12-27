"""A project's dependencies are the operator's: a tree where contributed
code is built can read them and cannot write to them, or anywhere else
outside itself."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from support import make_project, offer
from sources import FILL, PLAN, WITHDRAW, fill_in, pos
from rave import shell

BWRAP = shutil.which("bwrap") is not None


def writes(n: int, path: str) -> str:
    """A contribution with a good term whose build writes to `path`."""
    return pos(n) + f'\n#eval show IO Unit from IO.FS.writeFile "{path}" "changed"\n'


@unittest.skipUnless(BWRAP, "needs bwrap")
class Deps(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.deps = self.tmp / "deps"
        (self.deps / "somelib").mkdir(parents=True)
        self.marker = self.deps / "somelib" / "marker"
        self.marker.write_text("as prepared")
        self.hub, self.bot = make_project(self.tmp, deps=self.deps)

    def submit(self, files) -> dict:
        n = self.bot.open_pr("someone")
        return self.bot.submit(n, offer(self.hub, self.hub.rev("refs/heads/main"), files(n)))

    def test_build_cannot_write_to_dependencies(self):
        r = self.submit(lambda n: {f"Contrib/P{n}.lean": writes(n, ".lake/packages/somelib/marker")})
        self.assertEqual((r["decision"], r["code"]), ("refuse", "build_failed"), r)
        self.assertEqual(self.marker.read_text(), "as prepared")

    def test_build_cannot_write_outside_its_tree(self):
        target = self.tmp / "elsewhere"
        ledger = self.bot.ledger_path
        # The dependencies are there for the build, read-only: the write fails.
        r = self.submit(lambda n: {f"Contrib/P{n}.lean": writes(n, str(self.deps / "new"))})
        self.assertEqual((r["decision"], r["code"]), ("refuse", "build_failed"), r)
        # The rest of the machine is not there for it at all: a write to
        # such a path goes to a file system that ends with the build.
        for path in (target, ledger):
            self.submit(lambda n: {f"Contrib/P{n}.lean": writes(n, str(path))})
        self.assertFalse(target.exists())
        self.assertFalse((self.deps / "new").exists())
        self.assertNotIn(b"changed", ledger.read_bytes())

    def test_build_can_read_dependencies_and_the_project_still_links(self):
        reads = lambda n: pos(n) + ('\n#eval show IO Unit from do\n'
                                    '  IO.println (← IO.FS.readFile ".lake/packages/somelib/marker")\n')
        self.assertEqual(self.submit(lambda n: {f"Contrib/P{n}.lean": reads(n)})["decision"], "accept")
        p = self.bot.open_pr("alice")
        r = self.bot.submit(p, offer(self.hub, self.hub.rev("refs/heads/main"), {
            f"Iface/P{p}/Withdraw.lean": fill_in(WITHDRAW, p), f"Contrib/P{p}.lean": fill_in(PLAN, p)}))
        self.assertEqual(r["decision"], "accept", r)
        r = self.submit(lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=p)})
        self.assertEqual(r["decision"], "accept", r)
        link = self.bot.link("Spec.PayAll")
        self.assertTrue(link["ok"] and link["program"]["ok"], link)
        out = subprocess.run([link["program"]["path"], "3", "4"], capture_output=True, text=True)
        self.assertEqual(out.stdout, "ok 3\n")
        # The tree without contributed code has the dependencies as its own
        # files, and the prepared ones are as they were.
        own = self.bot.state / "trusted" / ".lake" / "packages"
        self.assertTrue(own.is_dir() and not own.is_symlink())
        self.assertEqual(self.marker.read_text(), "as prepared")


class NoSandbox(unittest.TestCase):
    def test_dependencies_need_a_sandbox(self):
        # Also for who said to go on without one: a build could write into them.
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(shell, "no_sandbox", lambda: "`bwrap` is not installed"), \
                mock.patch.dict(os.environ, {shell.UNCONFINED: "1"}):
            with self.assertRaisesRegex(shell.ShellError, "needs bwrap"):
                make_project(Path(tmp), deps=Path(tmp))


if __name__ == "__main__":
    unittest.main()
