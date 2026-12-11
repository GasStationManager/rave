"""A merged contribution that stops building: its build ran a step whose
outcome depends on the machine. The project keeps working without it, the
ledger says which pull request it is, and it can be removed."""

import io
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from support import make_project, offer, chain_ok, TOY
from sources import pos
from rave import shell
from rave.shell import ShellError
from rave.__main__ import main

BWRAP = shutil.which("bwrap") is not None


#: Stands for what differs between machines and a build can still see: an
#: entry of the search path, which the tests add and take away.
MARK = "/only/on/this/machine"


def here_only(n: int, marker: str = MARK, otherwise: str = 'throw (IO.userError "not on this machine")') -> str:
    """A contribution with a good term whose build goes through only where
    the search path names `marker`."""
    return pos(n) + ('\n#eval show IO Unit from do\n'
                     f'  unless (((← IO.getEnv "PATH").getD "").splitOn ":").contains "{marker}" do\n'
                     f'    {otherwise}\n')


def needs(n: int, other: int) -> str:
    """A good term in a file that imports pull request `other`'s."""
    return pos(n, head=f"public import Contrib.P{other}\n")


@unittest.skipUnless(BWRAP, "needs bwrap")
class Broken(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.hub, self.bot = make_project(self.tmp)
        self.plain = shell.FIXED_PATH
        self.addCleanup(self.here, False)
        self.here(True)

    def here(self, yes: bool) -> None:
        """Be the machine the contribution builds on, or another."""
        shell.FIXED_PATH = self.plain + (":" + MARK if yes else "")

    def main(self) -> str:
        return self.hub.rev("refs/heads/main")

    def submit(self, author: str, files) -> tuple[int, dict]:
        n = self.bot.open_pr(author)
        return n, self.bot.submit(n, offer(self.hub, self.main(), files(n)))

    def merge(self, author: str, files) -> int:
        n, r = self.submit(author, files)
        self.assertEqual(r["decision"], "accept", r)
        return n

    def move_machine(self):
        """What the build saw is gone, and so is everything compiled here."""
        self.here(False)
        shutil.rmtree(self.bot.cache)

    def events(self, kind: str) -> list[dict]:
        return [e for e in self.bot.ledger() if e["event"] == kind]

    def test_project_goes_on_and_the_contribution_can_be_removed(self):
        good = self.merge("alice", lambda n: {f"Contrib/P{n}.lean": pos(n)})
        bad = self.merge("mallory", lambda n: {f"Contrib/P{n}.lean": here_only(n)})
        dep = self.merge("bob", lambda n: {f"Contrib/P{n}.lean": needs(n, bad)})
        self.move_machine()

        with self.subTest("status says which pull requests do not build"):
            s = self.bot.status()
            self.assertEqual(s["broken"]["removed"], [bad, dep])
            self.assertEqual(s["broken"]["modules"], [f"Contrib.P{bad}", f"Contrib.P{dep}"])
            self.assertEqual([c["id"] for c in s["contributions"]], [good])
            self.assertIn("Spec.Pos", s["solved_roots"])

        with self.subTest("the ledger names them once, with their authors"):
            self.bot.status()
            noted = self.events("broken")
            self.assertEqual([(e["pr"], e["author"]) for e in noted], [(bad, "mallory"), (dep, "bob")])
            self.assertEqual(noted[0]["modules"], [f"Contrib.P{bad}"])
            self.assertEqual([e["imports"] for e in noted], [[], [bad]])
            self.assertIn("not on this machine", noted[0]["log_tail"])
            self.assertTrue(chain_ok(self.bot.ledger_path))

        with self.subTest("another pull request is gated and merged"):
            later = self.merge("carol", lambda n: {f"Contrib/P{n}.lean": pos(n)})

        with self.subTest("one that imports the broken one is refused"):
            _, r = self.submit("dave", lambda n: {f"Contrib/P{n}.lean": needs(n, bad)})
            self.assertEqual((r["decision"], r["code"]), ("refuse", "build_failed"), r)

        with self.subTest("a root is linked from what builds"):
            r = self.bot.link("Spec.Pos")
            self.assertTrue(r["ok"], r)

        with self.subTest("the broken ones are removed, whole"):
            cut = self.bot.excise(None, "does not build")
            self.assertEqual(cut["removed"], [bad, dep])
            files = self.hub.files(self.main())
            self.assertFalse([f for f in files if f"P{bad}" in f or f"P{dep}" in f], files)
            self.assertIn(f"Contrib/P{good}.lean", files)
            self.assertIn(f"Contrib/P{later}.lean", files)
            e = self.events("excised")[-1]
            self.assertEqual(e["authors"], {str(bad): "mallory", str(dep): "bob"})
            self.assertEqual(self.hub.out("log", "-1", "--format=%s", self.main()).strip(),
                             f"Excise P{bad}, P{dep}: does not build")

        with self.subTest("main then builds from nothing, all of it"):
            shutil.rmtree(self.bot.cache)
            self.assertEqual(self.bot.status()["broken"], {"modules": [], "removed": [], "paths": mock.ANY})
            self.assertEqual(self.bot.unbuilt(self.main()), [])
            self.assertEqual(self.bot.excise(None, "again")["commit"], None)
            self.assertEqual(self.bot.recover(grace=0), [])

    def test_one_broken_pull_request_is_removed_by_number(self):
        bad = self.merge("mallory", lambda n: {f"Contrib/P{n}.lean": here_only(n)})
        dep = self.merge("bob", lambda n: {f"Contrib/P{n}.lean": needs(n, bad)})
        self.move_machine()
        cut = self.bot.excise(bad, "does not build")
        self.assertEqual(cut["removed"], [bad])
        # What imported it has nothing to build on, and is listed until it goes too.
        self.assertEqual(self.bot.status()["broken"]["removed"], [dep])
        self.assertEqual(self.bot.excise(None, "built on P%d" % bad)["removed"], [dep])
        self.assertEqual(self.bot.status()["broken"]["removed"], [])

    def test_the_people_concerned_are_told(self):
        sys.path.insert(0, str(Path(__file__).resolve().parent.parent / ".github"))
        import report
        bad = self.merge("mallory", lambda n: {f"Contrib/P{n}.lean": here_only(n)})
        dep = self.merge("bob", lambda n: {f"Contrib/P{n}.lean": needs(n, bad)})
        self.move_machine()
        hub, state, written = str(self.hub.path), str(self.bot.state), str(self.tmp / "written.json")
        quiet = mock.patch("sys.stdout", io.StringIO())
        quiet.start()
        self.addCleanup(quiet.stop)
        self.assertEqual(main(["status", "--hub", hub, "--state", state, "--written", written]), 0)
        told = report.notices(written)
        self.assertEqual(sorted(told), [bad, dep])
        self.assertIn("not on this machine", told[bad])
        self.assertIn(f"It imports #{bad}", told[dep])
        # The file gathers what all the commands of one job wrote; the next job starts a new one.
        Path(written).unlink()
        self.assertEqual(main(["status", "--hub", hub, "--state", state, "--written", written]), 0)
        self.assertEqual(report.notices(written), {})
        Path(written).unlink()
        self.assertEqual(main(["excise", "--hub", hub, "--state", state, "--written", written,
                               "--broken", "--reason", "does not build"]), 0)
        told = report.notices(written)
        self.assertEqual(sorted(told), [bad, dep])
        self.assertIn("removed from main", told[dep])
        self.assertIn("open a new pull request", told[bad])

    def test_what_did_not_build_is_tried_again_only_when_asked(self):
        bad = self.merge("mallory", lambda n: {f"Contrib/P{n}.lean": here_only(n)})
        self.move_machine()
        self.assertEqual(self.bot.status()["broken"]["removed"], [bad])
        self.here(True)
        self.assertEqual(self.bot.status()["broken"]["removed"], [bad])
        s = self.bot.status(again=True)
        self.assertEqual(s["broken"]["removed"], [])
        self.assertEqual([c["id"] for c in s["contributions"]], [bad])
        self.assertEqual(len(self.events("broken")), 1)

    def test_a_build_that_never_ends(self):
        self.bot.build_timeout = 60
        bad = self.merge("mallory", lambda n: {
            f"Contrib/P{n}.lean": here_only(n, otherwise="repeat (IO.sleep 1000)")})
        good = self.merge("alice", lambda n: {f"Contrib/P{n}.lean": pos(n)})
        self.here(False)
        for commit in self.hub.out("rev-list", "-n", "2", self.main()).split():
            shutil.rmtree(self.bot.cache / commit)
        self.bot.build_timeout = 15
        s = self.bot.status()
        self.assertEqual(s["broken"]["removed"], [bad])
        self.assertEqual([c["id"] for c in s["contributions"]], [good])
        self.assertEqual(self.bot.excise(bad, "never ends")["removed"], [bad])

    def test_the_projects_own_files_must_build(self):
        src = self.tmp / "src"
        shutil.copytree(TOY, src)
        (src / "Spec" / "Pos.lean").write_text("module\ntheorem wrong : 1 = 2 := rfl\n")
        other = self.tmp / "other"
        other.mkdir()
        _, bot = make_project(other, source=src)
        with self.assertRaisesRegex(ShellError, "main does not build.*Spec.Pos"):
            bot.status()


if __name__ == "__main__":
    unittest.main()
