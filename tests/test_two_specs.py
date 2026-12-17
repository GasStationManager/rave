"""Two roots whose specifications do not load together. Each root is linked
against the specification it is built on: the challenge imports the
specification modules the link reaches and no other. A root's name must
still mean one statement, so a second module that declares it stops the
link."""

import shutil
import tempfile
import unittest
from pathlib import Path

from support import make_project, offer
from rave.init import init

STRONG = shutil.which("bwrap") is not None


def spec(name: str, value: str) -> str:
    """A specification of its own: `Shared.Limit` is declared by each of
    them, differently, so no file can import two."""
    return (f"module\n\n@[expose] public def Shared.Limit : Nat := {value}\n\n"
            f"/-- A number above the limit. -/\n"
            f"@[expose] public def Spec.{name}.Root : Type := {{ n : Nat // Shared.Limit < n }}\n")


def fill(n: int, name: str, value: str) -> str:
    return (f"module\npublic import Spec.{name}\n\npublic section\n\nnamespace Contrib.P{n}\n"
            f"def term : Spec.{name}.Root := ⟨{value}, by decide⟩\nend Contrib.P{n}\n")


class TwoSpecs(unittest.TestCase):
    def test_roots_with_specifications_of_their_own(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            proj = tmp / "two"
            init(proj, root="One")
            (proj / "Spec" / "One.lean").write_text(spec("One", "1"))
            (proj / "Spec" / "Two.lean").write_text(spec("Two", "2"))
            toml = (proj / "rave.toml").read_text()
            self.assertIn('roots = ["Spec.One"]', toml)
            (proj / "rave.toml").write_text(
                toml.replace('roots = ["Spec.One"]', 'roots = ["Spec.One.Root", "Spec.Two.Root"]'))
            hub, bot = make_project(tmp / "hosted", source=proj)
            for name, value in (("One", "2"), ("Two", "3")):
                n = bot.open_pr("carol")
                r = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), {f"Contrib/P{n}.lean": fill(n, name, value)}))
                self.assertEqual(r["decision"], "accept", r)
            for k, name in ((1, "One"), (2, "Two")):
                link = bot.link(f"Spec.{name}.Root")
                self.assertTrue(link["ok"], link)
                self.assertEqual(link["spec"], [f"Spec.{name}"])
                self.assertEqual(link["strong"]["ran"], STRONG)
                if STRONG:
                    self.assertEqual(link["strong"]["outcome"], "accepted", link["strong"])
                main = hub.rev("refs/heads/main")
                challenge = hub.read(main, f"Link/C{k}.lean").decode()
                self.assertIn(f"public import Spec.{name}\n", challenge)
                self.assertEqual(challenge.count("import"), 1, challenge)
            self.assertEqual(bot.status()["open"], [])

            # A third module declares the first root again, as something easier.
            rival = ("module\n\n@[expose] public def Shared.Limit : Nat := 0\n\n"
                     "@[expose] public def Spec.One.Root : Type := { n : Nat // Shared.Limit < n }\n")
            main = hub.rev("refs/heads/main")
            hub.git("update-ref", "refs/heads/main", offer(hub, main, {"Spec/Again.lean": rival}))
            link = bot.link("Spec.One.Root")
            self.assertFalse(link["ok"], link)
            self.assertEqual(link["code"], "root_ambiguous")
            self.assertIn("Spec.Again", link["detail"])
            self.assertFalse(link["strong"]["ran"])
            # The other root is not touched by it.
            self.assertTrue(bot.link("Spec.Two.Root")["ok"])


if __name__ == "__main__":
    unittest.main()
