"""The core's own checks on generated cases, and the command line."""

import io
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from support import make_project, offer
from sources import pos
from rave import shell
from rave.__main__ import main as cli


class Core(unittest.TestCase):
    def test_selfcheck(self):
        r = shell.core({"op": "selfcheck", "n": 3000, "seed": 7})
        self.assertEqual(r["failures"], [])
        c = r["counts"]
        # A clean run means something only if the cases reached each property.
        for name in ["sound: something solved", "alarm", "root solved", "work list not empty",
                     "excise: cascade", "independence: both accepted", "accept contribution",
                     "accept interface", "accept library",
                     "accept: a module with a compiler copy",
                     "link: a random selection is refused",
                     "control: first-merged cannot link a solved interface",
                     "control: same number, second PR refused after the first merges"]:
            self.assertGreater(c.get(name, 0), 100, name)
        refused = {k for k in c if k.startswith("refuse ")}
        self.assertGreaterEqual(len(refused), 19, refused)
        for code in ("declaration", "namespace", "not_module", "probe_missing", "probe_ambiguous"):
            self.assertGreater(c.get(f"refuse {code}", 0), 20, code)

    def test_defaults_are_filled_in(self):
        c = shell.core({"op": "config", "config": {"extra_extensions": ["x"]}})
        self.assertEqual(c["axioms"], ["propext", "Classical.choice", "Quot.sound"])
        self.assertEqual(c["import_roots"], ["Init", "Std"])
        self.assertIn("x", c["extensions"])
        self.assertNotIn("Lean.Parser.parserExtension", c["extensions"])

    def test_command_line(self):
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = make_project(Path(tmp))
            args = ["--hub", str(hub.path), "--state", str(bot.state)]

            def run(*argv):
                out = io.StringIO()
                with redirect_stdout(out):
                    rc = cli(list(argv))
                return rc, out.getvalue()

            rc, out = run("open", *args, "--author", "alice")
            self.assertEqual((rc, out.strip()), (0, "1"))
            head = offer(hub, hub.rev("refs/heads/main"), {"Contrib/P1.lean": pos(1)})
            rc, out = run("submit", *args, "--pr", "1", "--head", head, "--dry-run")
            self.assertEqual((rc, out.strip()), (0, "accept"))
            rc, out = run("submit", *args, "--pr", "1", "--head", head)
            self.assertEqual(rc, 0)
            self.assertIn("merged as", out)
            rc, out = run("status", *args)
            self.assertIn("root Spec.Pos: solved", out)
            self.assertIn("root Spec.PayAll: open", out)
            rc, out = run("link", *args, "--root", "Spec.Pos")
            self.assertEqual(rc, 0)
            self.assertIn("def term : Spec.Pos := l0", out)
            bad = offer(hub, hub.rev("refs/heads/main"), {"Spec/Pos.lean": "def Spec.Pos : Type := Nat\n"})
            rc, out = run("submit", *args, "--pr", "2", "--head", bad)
            self.assertEqual((rc, out.strip()), (1, "refuse: not_added Spec/Pos.lean"))


if __name__ == "__main__":
    unittest.main()
