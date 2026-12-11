"""The strong tier: Lean's own judge, `lake comparator`, on a root."""

import shutil
import tempfile
import unittest
from pathlib import Path

from support import TOY
from rave import shell

CHALLENGE = ("module\npublic import Spec.Pos\n\npublic section\nnamespace Link.R1\n\n"
             "def term : Spec.Pos := sorry\n\nend Link.R1\n")

SOLUTIONS = {
    "sound": ("accepted", "def term : Spec.Pos := ⟨1, by decide⟩"),
    "sorry": ("rejected", "theorem cheat : False := sorry\ndef term : Spec.Pos := ⟨0, cheat.elim⟩"),
    "axiom": ("rejected", "axiom cheat : False\ndef term : Spec.Pos := ⟨0, cheat.elim⟩"),
    "another type": ("rejected", "def term : Nat := 1"),
}

TERM = {"kind": "def", "level_params": 0, "is_sort": False, "domains": [],
        "result": {"const": "Spec.Pos"}, "dependent": False}
PROBE = {"module": "Link.R1", "found": True, "imports": ["Init"], "replay_ok": True,
         "declarations": [], "extensions": [], "axioms": [], "self": None, "term": TERM}


class Strong(unittest.TestCase):
    @unittest.skipUnless(shutil.which("bwrap"), "lake comparator needs bwrap")
    def test_the_judge(self):
        config = shell.core({"op": "link", "root": "Spec.Pos", "revision": 1, "contributions": [
            {"id": 3, "provides": "Spec.Pos", "requires": []}]})["comparator"]
        self.assertEqual(config["definition_names"], ["Link.R1.term"])
        for name, (expected, body) in SOLUTIONS.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                dir = Path(tmp)
                shutil.copytree(TOY, dir, dirs_exist_ok=True)
                (dir / "Link").mkdir()
                (dir / "Link/C1.lean").write_text(CHALLENGE)
                (dir / "Link/R1.lean").write_text(
                    f"module\npublic import Spec.Pos\n@[expose] public section\n"
                    f"namespace Link.R1\n{body}\nend Link.R1\n")
                import json
                (dir / "Link/R1.comparator.json").write_text(json.dumps(config))
                outcome, out = shell.strong_check(dir, "Link/R1.comparator.json", paranoid=False)
                self.assertEqual(outcome, expected, out)

    def test_what_the_core_makes_of_its_answer(self):
        base = {"op": "check_link", "config": {}, "root": "Spec.Pos", "revision": 1,
                "module": "Link.R1", "probes": [PROBE],
                "bindings": [{"iface": "Spec.Pos", "contrib": 3, "args": []}]}
        self.assertEqual(shell.core({**base, "strong": None}),
                         {"ok": True, "level": "compiled", "records": []})
        self.assertEqual(shell.core({**base, "strong": True}),
                         {"ok": True, "level": "verified",
                          "records": ["verified/R1.json", "verified/P3.json"]})
        refused = shell.core({**base, "strong": False})
        self.assertEqual((refused["ok"], refused["code"]), (False, "strong_rejected"))
        # The compile-tier check comes first: a link of the wrong type is
        # refused for that, whatever the strong tier said.
        wrong = {**PROBE, "term": {**TERM, "result": {"const": "Nat"}}}
        refused = shell.core({**base, "probes": [wrong], "strong": True})
        self.assertEqual((refused["ok"], refused["code"]), (False, "term_shape"))


if __name__ == "__main__":
    unittest.main()
