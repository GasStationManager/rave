"""`rave init` writes a project that works: its example root can be solved
through the gate as it stands, and its workflow names a released version."""

import contextlib
import io
import json
import tempfile
import tomllib
import unittest
from pathlib import Path

from support import make_project, offer
import rave as package
from rave.__main__ import main as rave
from rave.init import init
from rave.shell import ShellError


class Init(unittest.TestCase):
    def test_a_new_project(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(rave(["init", str(tmp / "sort-things"), "--root", "Sorted"]), 0)
            said, proj = out.getvalue(), tmp / "sort-things"
            for path in ("rave.toml", "lakefile.toml", "lean-toolchain", "lake-manifest.json", ".gitignore",
                         "Spec/Sorted.lean", ".github/workflows/rave.yml", "README.md", "CONTRIBUTING.md"):
                self.assertTrue((proj / path).is_file(), path)
                self.assertIn(f"wrote {path}", said)
            self.assertIn("Workflow permissions", said)
            cfg = tomllib.loads((proj / "rave.toml").read_text())
            self.assertEqual((cfg["roots"], cfg["backend"]), (["Spec.Sorted"], "lean"))
            self.assertEqual(tomllib.loads((proj / "lakefile.toml").read_text())["name"], "sort-things")
            # Lake reads the manifest's name as a Lean name, so one with a hyphen is quoted there.
            self.assertEqual(json.loads((proj / "lake-manifest.json").read_text())["name"], "«sort-things»")
            # The workflow uses a released version of rave, the major one of this checkout.
            major = "v" + package.__version__.split(".")[0]
            flow = (proj / ".github/workflows/rave.yml").read_text()
            self.assertEqual(flow.count(f"GasStationManager/rave@{major}\n"), flow.count("GasStationManager/rave@"))
            self.assertIn(f"(version {major})", (proj / "CONTRIBUTING.md").read_text())
            # Not twice, and nothing that is there is written over.
            with self.assertRaises(ShellError):
                init(proj)
            (tmp / "kept").mkdir()
            (tmp / "kept" / "README.md").write_text("mine\n")
            self.assertNotIn("README.md", init(tmp / "kept"))
            self.assertEqual((tmp / "kept" / "README.md").read_text(), "mine\n")
            for bad in ({"name": "9lives"}, {"root": "sorted"}, {"root": "Spec.Sorted"}):
                with self.assertRaises(ShellError):
                    init(tmp / "bad", **bad)
            # The project as written goes through the gate: its example root is solved.
            hub, bot = make_project(tmp / "hosted", source=proj)
            n = bot.open_pr("carol")
            fill = (f"module\npublic import Spec.Sorted\n\npublic section\n\nnamespace Contrib.P{n}\n"
                    f"def term : Spec.Sorted := ⟨1, by decide⟩\nend Contrib.P{n}\n")
            r = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), {f"Contrib/P{n}.lean": fill}))
            self.assertEqual(r["decision"], "accept", r)
            self.assertEqual(bot.status()["open"], [])


if __name__ == "__main__":
    unittest.main()
