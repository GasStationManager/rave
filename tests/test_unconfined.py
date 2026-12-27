"""Where there is no sandbox: nothing that contributed code can influence is
run, unless the user says to go on; and the result says which it was."""

import contextlib
import io
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from support import make_project, offer
from sources import pos
from test_contribute import GH, URL
from rave import shell, worker
from rave.__main__ import main as rave
from rave.contribute import Clone

SANDBOX = shell.no_sandbox() is None


class Unconfined(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls._tmp.name)
        cls.hub, cls.bot = make_project(cls.tmp)
        cls.dir = cls.tmp / "clone"
        subprocess.run(["git", "clone", "-q", str(cls.hub.path), str(cls.dir)], check=True)
        for args in (["remote", "set-url", "origin", URL], ["config", f"url.{cls.hub.path}.insteadOf", URL],
                     ["config", "user.name", "Carol"], ["config", "user.email", "carol@example.org"]):
            subprocess.run(["git", "-C", str(cls.dir), *args], check=True)
        (cls.dir / "Contrib").mkdir(exist_ok=True)
        (cls.dir / "Contrib" / "P7.lean").write_text(pos(7))
        # A machine where bwrap is there and is denied what it needs, and `gh`.
        (cls.tmp / "bin").mkdir()
        for name, text in {"bwrap": '#!/bin/sh\necho "bwrap: setting up uid map: Permission denied" >&2\nexit 1\n',
                           "gh": GH}.items():
            (cls.tmp / "bin" / name).write_text(text)
            (cls.tmp / "bin" / name).chmod(0o755)

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def setUp(self):
        env = mock.patch.dict(os.environ, {"PATH": f"{self.tmp / 'bin'}:{os.environ['PATH']}",
                                           "FAKE_GH": str(self.tmp / "gh.json")})
        env.start()
        self.addCleanup(env.stop)            # also takes away what `--unconfined` sets
        os.environ.pop(shell.UNCONFINED, None)

    def cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = rave([args[0], "-C", str(self.dir), *args[1:]])
        return rc, out.getvalue()

    def test_commands_that_build_stop(self):
        with mock.patch.object(shell, "run_bounded", side_effect=AssertionError("something was run")):
            for args in (["check"], ["send", "--branch", "b"], ["work"], ["work", "--fresh"], ["claim", "Spec.Pos"],
                         ["worker", "--agent", "false"]):
                with self.subTest(args[0]):
                    rc, text = self.cli(*args)
                    self.assertEqual(rc, 2, text)
                    self.assertIn("`bwrap` is installed and does not work: bwrap: setting up uid map", text)
                    self.assertIn("apt install bubblewrap", text)
                    self.assertIn("--unconfined", text)
        # Nothing was claimed or sent on the way.
        self.assertEqual(self.hub.out("for-each-ref", "--format=%(refname)", "refs/heads"), "refs/heads/main")
        asked = json.loads((self.tmp / "gh.json").read_text())
        self.assertFalse([a for a in asked if "POST" in a or a[:2] == ["pr", "ready"]])

    def test_not_installed_is_said(self):
        which = shutil.which
        with mock.patch.object(shell.shutil, "which", lambda name, **kw: None if name == "bwrap" else which(name, **kw)):
            rc, text = self.cli("check")
        self.assertEqual(rc, 2, text)
        self.assertIn("`bwrap` is not installed", text)

    def test_the_gate_stops_too_and_judges_nothing(self):
        n = self.bot.open_pr("carol")
        head, main = offer(self.hub, self.hub.rev("refs/heads/main"), {f"Contrib/P{n}.lean": pos(n)}), self.hub.rev("refs/heads/main")
        before = len(self.bot.ledger())
        with self.assertRaisesRegex(shell.ShellError, "cannot be confined"):
            self.bot.submit(n, head)
        self.assertEqual((len(self.bot.ledger()), self.hub.rev("refs/heads/main")), (before, main))
        # A word that is not the one asked for does not count as it.
        for other in ("0", "false", ""):
            os.environ[shell.UNCONFINED] = other
            with self.assertRaises(shell.ShellError):
                shell.confining()

    def test_who_says_so_goes_on_and_is_told(self):
        rc, text = self.cli("check", "--unconfined")
        self.assertEqual(rc, 0, text)
        self.assertIn("P7: accept", text)
        self.assertIn("BUILT UNCONFINED", text)
        # The agent of a worker that was told so runs `check` itself.
        self.assertEqual(os.environ[shell.UNCONFINED], "1")
        self.assertEqual(worker.run(Clone(self.dir), "false", only=["Spec.Nothing"]), [])
        n = self.bot.open_pr("carol")
        r = self.bot.submit(n, offer(self.hub, self.hub.rev("refs/heads/main"), {f"Contrib/P{n}.lean": pos(n)}), dry_run=True)
        self.assertEqual((r["decision"], r["build"]["confined"]), ("accept", False), r)
        self.assertIs(self.bot.ledger()[-1]["build"]["confined"], False)

    @unittest.skipUnless(SANDBOX, "needs bwrap")
    def test_with_a_sandbox_it_is_used_and_said(self):
        os.environ["PATH"] = os.environ["PATH"].split(":", 1)[1]
        # Being told to go on without one is no reason not to use it.
        for args in ([], ["--unconfined"]):
            rc, text = self.cli("check", *args)
            self.assertEqual(rc, 0, text)
            self.assertIn("built in the sandbox", text)


if __name__ == "__main__":
    unittest.main()
