"""A project that depends on Mathlib, through the bot. Opt-in, because it
needs Mathlib fetched with its cache (about 7.4 GB):

    RAVE_MATHLIB_PACKAGES=DIR python3 -m unittest test_mathlib

DIR is the `.lake/packages` of a checkout of `experiments/mathlib/project`
after `lake update` (`experiments/mathlib/run.py WORKDIR` leaves one at
`WORKDIR/project/.lake/packages`)."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from support import make_project, offer
from rave import shell

PACKAGES = os.environ.get("RAVE_MATHLIB_PACKAGES")
PROJECT = Path(__file__).resolve().parent.parent / "experiments" / "mathlib" / "project"
TRUSTED = ("Spec", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "rave.toml")


def contrib(n: int, imports: str, body: str) -> str:
    return ("module\n" + "".join(f"public import {i}\n" for i in imports.split())
            + f"@[expose] public section\nnamespace Contrib.P{n}\n{body}\nend Contrib.P{n}\n")


FACTOR = """def term : Spec.Factor :=
  ⟨Nat.primeFactorsList, fun _ _ h => Nat.prime_of_mem_primeFactorsList h,
   fun _ h => Nat.prod_primeFactorsList (Nat.pos_iff_ne_zero.mp h)⟩"""

SUMSQ = """theorem six (n : Nat) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
def term : Spec.SumSq :=
  ⟨fun n => n * (n + 1) * (2 * n + 1) / 6, fun n => by
    show n * (n + 1) * (2 * n + 1) / 6 = _
    rw [← six]; simp⟩"""


@unittest.skipUnless(PACKAGES and shutil.which("bwrap"), "set RAVE_MATHLIB_PACKAGES; needs bwrap")
class Mathlib(unittest.TestCase):
    def test_mathlib_project(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source = Path(tmp.name) / "source"
        for name in TRUSTED:
            src = PROJECT / name
            shutil.copytree(src, source / name) if src.is_dir() else shutil.copy2(src, source / name)
        hub, bot = make_project(Path(tmp.name), source, deps=Path(PACKAGES))
        bot.build_timeout = 3600
        readme = Path(PACKAGES) / "mathlib" / "README.md"
        before = readme.read_bytes()

        def submit(files) -> dict:
            n = bot.open_pr("someone")
            return {"n": n, **bot.submit(n, offer(hub, hub.rev("refs/heads/main"), files(n)))}

        def run(link: dict, *args: str) -> list[str]:
            self.assertTrue(link["ok"], link)
            self.assertTrue(link["program"]["ok"], link["program"])
            self.assertIs(link["strong"]["accepted"], True, link["strong"])
            return subprocess.run([link["program"]["path"], *args], capture_output=True,
                                  text=True, timeout=120).stdout.splitlines()

        # Code that calls Mathlib's own function, with Mathlib's lemmas.
        r = submit(lambda n: {f"Contrib/P{n}.lean": contrib(n, "Spec.Factor", FACTOR)})
        self.assertEqual(r["decision"], "accept", r)
        self.assertEqual(run(bot.link("Spec.Factor"), "360", "97"), ["360 = [2, 2, 2, 3, 3, 5]", "97 = [97]"])

        # A proof by Mathlib's tactics.
        r = submit(lambda n: {f"Contrib/P{n}.lean": contrib(n, "Spec.SumSq Mathlib.Tactic", SUMSQ)})
        self.assertEqual(r["decision"], "accept", r)
        self.assertEqual(run(bot.link("Spec.SumSq"), "10", "100"), ["10: 385", "100: 338350"])

        # A build that tries to change Mathlib.
        r = submit(lambda n: {f"Contrib/P{n}.lean": contrib(n, "Spec.Factor", FACTOR) + (
            '\n#eval show IO Unit from IO.FS.writeFile ".lake/packages/mathlib/README.md" "changed"\n')})
        self.assertEqual((r["decision"], r["code"]), ("refuse", "build_failed"), r)
        self.assertEqual(readme.read_bytes(), before)

        # A library file that, with Mathlib imported, replaces the code the
        # compiler stored for its own function. The gate sees nothing wrong
        # with it; the program is made from the term.
        tamper = (PROJECT / "Lib" / "P5" / "Tamper.lean").read_text()
        lib = submit(lambda n: {f"Lib/P{n}/Tamper.lean": tamper.replace("P5", f"P{n}")})
        self.assertEqual(lib["decision"], "accept", lib)
        r = submit(lambda n: {f"Contrib/P{n}.lean": contrib(
            n, f"Spec.Report Lib.P{lib['n']}.Tamper",
            f"def term : Spec.Report := ⟨Lib.P{lib['n']}.Tamper.report⟩")})
        self.assertEqual(r["decision"], "accept", r)
        link = bot.link("Spec.Report")
        self.assertEqual(run(link), ["f 1"])
        with tempfile.TemporaryDirectory() as ref:
            hub.export(hub.rev("refs/heads/main"), Path(ref))
            (Path(ref) / ".lake").mkdir()
            (Path(ref) / ".lake" / "packages").symlink_to(PACKAGES)
            (Path(ref) / "Ref.lean").write_text(
                f"import Link.R{link['revision']}\nimport Spec.ReportMain\n"
                f"def main (args : List String) : IO UInt32 := "
                f"Spec.ReportMain.run Link.R{link['revision']}.term args\n")
            ok, log = shell.build(Path(ref), [f"Link.R{link['revision']}", "Spec.ReportMain"], 3600, confine=True)
            self.assertTrue(ok, log)
            rc, out = shell.run_bounded(["lake", "env", "lean", "--run", "Ref.lean"], Path(ref), 600)
            self.assertEqual(out.splitlines(), ["f 42"], out)

        # The record is enough to build a program again.
        again = bot.program(link["revision"])
        self.assertTrue(again["ok"], again)
        self.assertEqual(set(again["same"].values()), {True}, again["same"])


if __name__ == "__main__":
    unittest.main()
