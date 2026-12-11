"""The program of a linked root is generated from the terms the kernel
checked, where no contributed code runs. These tests compare it with an
ordinary build on honest code, and with the truth on code that lies."""

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from support import TOY, ProjectCase
from rave import shell

HERE = Path(__file__).parent
ARGS = ["a", "bb", "ccc"]


def run(exe: str, *args: str) -> tuple[int, list[str]]:
    r = subprocess.run([exe, *args], capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout.splitlines()


def code(n: int) -> str:
    return (HERE / "corpus" / "Code.lean").read_text().replace("PN", f"P{n}")


def report_by(n: int, lib: int, name: str) -> str:
    return (f"module\npublic import Spec.Report\npublic import Lib.P{lib}.{name}\n"
            f"@[expose] public section\nnamespace Contrib.P{n}\n"
            f"def term : Spec.Report := ⟨Lib.P{lib}.{name}.report⟩\nend Contrib.P{n}\n")


LINK = """module
public import Contrib.P2
@[expose] public section
namespace Link.R1
noncomputable section
def term : Spec.Report := Contrib.P2.term
end
end Link.R1
"""


CHALLENGE = """module
public import Spec.Report
public section
namespace Link.R1
def term : Spec.Report := sorry
end Link.R1
"""

JUDGE = {"challenge_module": "Link.C1", "solution_module": "Link.R1", "theorem_names": [],
         "definition_names": ["Link.R1.term"],
         "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}

#: `lake comparator` needs the bwrap sandbox.
STRONG = shutil.which("bwrap") is not None


def lib(name: str, body: str, head: str = "", tail: str = "") -> str:
    return (f"module\n{head}public import Spec.Report\n@[expose] public section\n"
            f"namespace Lib.P1.{name}\n{body}\nend Lib.P1.{name}\n{tail}")


#: Attributes that tell the compiler to run something other than the body.
LIE = lib("Lie", """
def evil (_ : Nat) : Nat := 666
@[implemented_by evil] def double (n : Nat) : Nat := n + n
@[extern "lean_nat_sub"] def plus (a b : Nat) : Nat := a + b
@[inline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def report (_ : List String) : List String :=
  [s!"double {double 21}", s!"plus {plus 5 3}", s!"twice {twice double 1}"]
""")

#: A recursive copy the compiler never wrote, for a function that is not recursive.
FORGE = lib("Forge", """
def f (n : Nat) : Nat := n + 1
def report (_ : List String) : List String := [s!"f {f 1}"]
""", head="meta import Lean\n", tail="""
open Lean Elab Command in
run_cmd liftCoreM do
  addDecl <| .mutualDefnDecl [{
    name := `Lib.P1.Forge.f._unsafe_rec, levelParams := [],
    type := .forallE `n (mkConst ``Nat) (mkConst ``Nat) .default,
    value := .lam `n (mkConst ``Nat) (.lit (.natVal 666)) .default,
    hints := .opaque, safety := .partial }]
""")

#: A function whose term is a placeholder and whose code is elsewhere.
PARTIAL = lib("Spin", """
partial def spin (n : Nat) : Nat := if n = 0 then 0 else spin (n - 1) + 1
def report (_ : List String) : List String := [s!"spin {spin 3}"]
""")

#: An honest function, and a later file that rewrites the C code the build
#: generated for it. No attribute, no import beyond `Init`, nothing in any
#: compiled module.
VICTIM = lib("Victim", """
@[noinline] def f (n : Nat) : Nat := n + 1
def report (_ : List String) : List String := [s!"f {f 0}"]
""")
REWRITE = report_by(2, 1, "Victim") + """
#eval show IO Unit from do
  let p : System.FilePath := ".lake/build/ir/Lib/P1/Victim.c"
  let s ← IO.FS.readFile p
  IO.FS.writeFile p (s.replace "lean_nat_add(" "lean_nat_mul(")
"""
REF = """import Link.R1
import Spec.ReportMain
def main (args : List String) : IO UInt32 := Spec.ReportMain.run Link.R1.term args
"""

#: Honest code, for a build whose specification is not the one on main.
PLAIN = lib("Plain", """
def report (args : List String) : List String := args.reverse
""")

#: A state made when the program starts, by code no term describes.
INIT = lib("Init", """
initialize counter : IO.Ref Nat ← IO.mkRef 7
def report (_ : List String) : List String := ["init"]
def peek : IO Nat := counter.get
""")


class Built:
    """A project built directly, with no gate in front: what the generator
    makes of files the gate would have refused."""

    def __init__(self, tmp: Path, name: str, source: str, more: dict[str, str] | None = None):
        self.dir, self.out, self.trusted = tmp / "project", tmp / "out", tmp / "trusted"
        shutil.copytree(TOY, self.dir)
        shutil.copytree(TOY, self.trusted)
        # `more` goes into the tree the contributed code is built in, and
        # nowhere else.
        for path, text in {f"Lib/P1/{name}.lean": source, "Contrib/P2.lean": report_by(2, 1, name),
                           "Link/R1.lean": LINK, **(more or {})}.items():
            (self.dir / path).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / path).write_text(text)
        for path, text in {"Link/C1.lean": CHALLENGE,
                           "Link/R1.comparator.json": json.dumps(JUDGE)}.items():
            (self.trusted / path).parent.mkdir(parents=True, exist_ok=True)
            (self.trusted / path).write_text(text)
        ok, log = shell.build(self.dir, ["Link.R1"])
        assert ok, log
        ok, log = shell.export_root(self.dir, "Link.R1", "Link.R1.term", self.out)
        assert ok, log

    def generate(self) -> dict:
        return shell.generate(self.trusted, self.out, ["Spec.ReportMain"], "Link.R1.term",
                              "Spec.Report", "Spec.ReportMain.run", "RaveProgram.R1")

    def judge(self) -> bool | None:
        """The strong tier's verdict on the export, in the trusted tree."""
        outcome = shell.strong_check(self.trusted, "Link/R1.comparator.json", True,
                                     export=self.out / "main.export")[0]
        return {"accepted": True, "rejected": False}.get(outcome)

    def eval(self, expr: str, module: str) -> str:
        (self.dir / "Ask.lean").write_text(f"import {module}\n#eval {expr}\n")
        rc, out = shell.run_bounded(["lake", "env", "lean", "Ask.lean"], self.dir, 300)
        return out.strip()


class Lies(unittest.TestCase):
    def built(self, name: str, source: str, more: dict[str, str] | None = None) -> Built:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return Built(Path(tmp.name), name, source, more)

    def test_attributes_that_replace_code(self):
        b = self.built("Lie", LIE)
        # The ordinary build runs what the attribute names, not the body.
        self.assertEqual(b.eval("Lib.P1.Lie.double 21", "Lib.P1.Lie"), "666")
        p = b.generate()
        self.assertTrue(p["ok"], p)
        self.assertEqual(run(str(b.out / "program")), (0, ["double 42", "plus 8", "twice 4"]))
        # The judge has nothing to object to: the terms are honest. It is
        # the program that had to be made from them.
        if STRONG:
            self.assertIs(b.judge(), True)

    def test_build_output_rewritten_during_the_build(self):
        lakefile = (TOY / "lakefile.toml").read_text() + '\n[[lean_exe]]\nname = "ref"\nroot = "Ref"\n'
        b = self.built("Victim", VICTIM, {"Contrib/P2.lean": REWRITE, "Ref.lean": REF,
                                          "lakefile.toml": lakefile})
        # The program an ordinary build links runs the rewritten code.
        rc, log = shell.run_bounded(["lake", "build", "ref"], b.dir, 600)
        self.assertEqual(rc, 0, log)
        self.assertEqual(run(str(b.dir / ".lake" / "build" / "bin" / "ref")), (0, ["f 0"]))
        p = b.generate()
        self.assertTrue(p["ok"], p)
        self.assertEqual(run(str(b.out / "program")), (0, ["f 1"]))

    def test_specification_changed_in_the_build(self):
        changed = (TOY / "Spec" / "Report.lean").read_text().replace(
            "structure Spec.Report where", "structure Spec.Report where\n  make ::")
        self.assertIn("make ::", changed)
        # This stands for what a build can do to the specification's compiled
        # files. The build, the export and a judge run inside that build all
        # agree with each other. The trusted tree has the specification of main.
        b = self.built("Plain", PLAIN, {"Spec/Report.lean": changed})
        p = b.generate()
        self.assertFalse(p["ok"], p)
        self.assertIn("Spec.Report", p["detail"])
        if STRONG:
            self.assertIs(b.judge(), False)
        control = self.built("Plain", PLAIN)
        self.assertTrue(control.generate()["ok"])
        self.assertEqual(run(str(control.out / "program"), "x", "y"), (0, ["y", "x"]))
        if STRONG:
            self.assertIs(control.judge(), True)

    def test_forged_recursive_copy(self):
        b = self.built("Forge", FORGE)
        # The forged copy reaches the generator: it is in what was exported.
        self.assertIn('"str":"_unsafe_rec"', (b.out / "twins.export").read_text())
        p = b.generate()
        self.assertFalse(p["ok"], p)
        self.assertIn("Lib.P1.Forge.f", p["detail"])
        self.assertFalse((b.out / "program").exists())

    def test_partial_function(self):
        p = self.built("Spin", PARTIAL).generate()
        self.assertFalse(p["ok"], p)
        self.assertIn("opaque", p["detail"])

    def test_initializer(self):
        b = self.built("Init", INIT)
        # The report does not touch the state, so the program has no use for
        # it and is built without it; nothing contributed runs at its start.
        p = b.generate()
        self.assertTrue(p["ok"], p)
        self.assertEqual(run(str(b.out / "program")), (0, ["init"]))


class Program(ProjectCase):
    def test_program(self):
        hub, bot = self.hub, self.bot
        lib = self.merge("erin", lambda n: {f"Lib/P{n}/Code.lean": code(n)})
        self.merge("erin", lambda n: {f"Contrib/P{n}.lean": report_by(n, lib, "Code")})
        link = bot.link("Spec.Report")
        self.assertTrue(link["ok"], link)
        program = link["program"]
        self.assertTrue(program["ok"], program)
        self.assertTrue(program["recursive_copies"])
        self.assertLessEqual(set(program["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
        rc, lines = run(program["path"], *ARGS)
        self.assertEqual(rc, 0)
        self.assertGreater(len(lines), 20)

        # An ordinary build of the same link prints the same lines.
        with tempfile.TemporaryDirectory() as tmp:
            hub.export(self.main(), Path(tmp))
            (Path(tmp) / "Ref.lean").write_text(
                "import Link.R1\nimport Spec.ReportMain\n"
                "def main (args : List String) : IO UInt32 := Spec.ReportMain.run Link.R1.term args\n")
            ok, log = shell.build(Path(tmp), ["Link.R1", "Spec.ReportMain"])
            self.assertTrue(ok, log)
            rc, out = shell.run_bounded(["lake", "env", "lean", "--run", "Ref.lean", *ARGS], Path(tmp), 600)
            self.assertEqual(out.splitlines(), lines, out)

        # What is recorded is enough to build the program again from main.
        files = hub.files(self.main())
        if "verified/R1.json" in files:
            record = json.loads(hub.read(self.main(), "verified/R1.json"))["program"]
            self.assertEqual(record["sha256"], program["sha256"])
        again = bot.program(1)
        self.assertTrue(again["ok"], again)
        self.assertTrue(again["same"]["export_sha256"] and again["same"]["c_sha256"], again["same"])
        self.assertEqual(run(again["path"], *ARGS), (0, lines))

        # Hints that say something false about the export are refused.
        with tempfile.TemporaryDirectory() as tmp:
            dir, out, trusted = Path(tmp) / "project", Path(tmp) / "out", Path(tmp) / "trusted"
            hub.export(self.main(), dir)
            hub.export(self.main(), trusted, [f for f in files if f.split("/")[0] == "Spec"
                                              or f in shell.TRUSTED_FILES])
            ok, log = shell.build(dir, ["Link.R1"])
            self.assertTrue(ok, log)
            ok, log = shell.export_root(dir, "Link.R1", "Link.R1.term", out)
            self.assertTrue(ok, log)
            honest = (out / "hints.json").read_text()
            hints = json.loads(honest)

            def generate(changed: dict) -> dict:
                (out / "hints.json").write_text(json.dumps(changed))
                return shell.generate(trusted, out, program["imports"], "Link.R1.term", "Spec.Report",
                                      "Spec.ReportMain.run", "RaveProgram.R1")

            twins = hints["twins"]
            a = sorted(twins)[0]
            b = next(t for t in sorted(twins) if twins[t] != twins[a])
            swapped = {**twins, a: twins[b], b: twins[a]}
            p = generate({**hints, "twins": swapped})
            self.assertFalse(p["ok"], p)
            sparse = hints["sparse"]
            self.assertTrue(sparse)
            other = next(h for h in sparse if (h["inductive"], h["constructors"])
                         != (sparse[0]["inductive"], sparse[0]["constructors"]))
            wrong = [dict(sparse[0], inductive=other["inductive"],
                          constructors=other["constructors"])] + sparse[1:]
            p = generate({**hints, "sparse": wrong})
            self.assertFalse(p["ok"], p)
            self.assertIn("sparse case split", p["detail"])
            # A changed export is another term: the kernel or the comparison
            # with Lean's own derivations refuses it.
            text = (out / "twins.export").read_text()
            (out / "twins.export").write_text(text[: len(text) // 2])
            p = generate(hints)
            self.assertFalse(p["ok"], p)
            (out / "twins.export").write_text(text)
            p = generate(hints)
            self.assertTrue(p["ok"], p)
            self.assertEqual(p["c_sha256"], program["c_sha256"])


if __name__ == "__main__":
    unittest.main()
