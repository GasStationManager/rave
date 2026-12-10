"""Pull requests the gate must refuse. Each names the refusal it expects.

The project already holds P1 (an interface and a plan) and P2 (a fill). After
every case main is where it was.
"""

import unittest
from pathlib import Path

from support import ProjectCase, offer
from sources import FILL, FOLD, GOOD_TERM, NEG, PLAN, WITHDRAW, fill_in, pos

TOY = Path(__file__).parent / "toy"


def contrib(n, **kw):
    return {"add": {f"Contrib/P{n}.lean": pos(n, **kw)}}


def with_good(n, extra_add=None, **kw):
    """A sound contribution, plus something else in the same pull request."""
    return {"add": {f"Contrib/P{n}.lean": pos(n), **(extra_add or {})}, **kw}


# ---- what the pull request touches: refused before anything is compiled ----

SCOPE = {
    "empty": ("empty_pr", lambda n: {}),
    "weakened spec": ("not_added", lambda n: with_good(n, {"Spec/Pos.lean": "def Spec.Pos : Type := Nat\n"})),
    "deleted spec": ("not_added", lambda n: with_good(n, remove=["Spec/Max.lean"])),
    "new spec file": ("path_not_allowed", lambda n: with_good(n, {"Spec/Extra.lean": "def Spec.Extra := Nat\n"})),
    "new root in config": ("not_added", lambda n: with_good(n, {"rave.toml": 'roots = ["Spec.Pos"]\n'})),
    "lakefile": ("not_added", lambda n: with_good(n, {"lakefile.toml": 'name = "toy"\n'})),
    "toolchain": ("not_added", lambda n: with_good(n, {"lean-toolchain": "leanprover/lean4:v4.0.0\n"})),
    "gate code": ("path_not_allowed", lambda n: with_good(n, {"gate/check.lean": "\n"})),
    "ci workflow": ("path_not_allowed", lambda n: with_good(n, {".github/workflows/x.yml": "on: push\n"})),
    "link file": ("path_not_allowed", lambda n: with_good(n, {"Link/R9.lean": "\n"})),
    "verification record": ("path_not_allowed", lambda n: with_good(n, {"verified/P2.json": "{}\n"})),
    "someone else's contribution, rewritten":
        ("not_added", lambda n: {"add": {"Contrib/P2.lean": fill_in(FILL, 2, W=1)[:-1] + "\n-- touched\n"}}),
    "someone else's contribution, deleted": ("not_added", lambda n: with_good(n, remove=["Contrib/P2.lean"])),
    "someone else's interface, rewritten":
        ("not_added", lambda n: with_good(n, {"Iface/P1/Withdraw.lean": fill_in(NEG, 1)})),
    "another number": ("wrong_number", lambda n: {"add": {f"Contrib/P{n + 100}.lean": pos(n + 100)}}),
    "number with a leading zero": ("path_not_allowed", lambda n: {"add": {f"Contrib/P0{n}.lean": pos(n)}}),
    "interface under another number":
        ("wrong_number", lambda n: with_good(n, {f"Iface/P{n + 1}/Neg.lean": fill_in(NEG, n + 1)})),
    "library and contribution together":
        ("mixed_kind", lambda n: with_good(n, {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)})),
    "nested contribution file": ("path_not_allowed", lambda n: with_good(n, {f"Contrib/P{n}/Extra.lean": "\n"})),
    "file name that is no Lean name":
        ("path_not_allowed", lambda n: with_good(n, {f"Iface/P{n}/bad-name.lean": "\n"})),
    "not a Lean file": ("path_not_allowed", lambda n: with_good(n, {f"Lib/P{n}/notes.txt": "\n"})),
    "symlink": ("file_mode", lambda n: {"add": {f"Contrib/P{n}.lean": "../Spec/Pos.lean"},
                                        "modes": {f"Contrib/P{n}.lean": "120000"}}),
    "executable bit": ("file_mode", lambda n: {"add": {f"Contrib/P{n}.lean": pos(n)},
                                               "modes": {f"Contrib/P{n}.lean": "100755"}}),
    "unrelated history": ("not_mergeable", lambda n: {"base": None, "add": {
        "Spec/Pos.lean": "def Spec.Pos : Type := Nat\n", f"Contrib/P{n}.lean": pos(n)}}),
}

# ---- what the compiled file holds ----

# A theorem of False put into the environment with the kernel switched off.
FORGED = """module
meta import Lean
public import Spec.Pos
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl <| .thmDecl { name := `Contrib.P@N@.bad, levelParams := [], type := mkConst ``False,
                        value := mkConst ``True.intro }

public section
namespace Contrib.P@N@
def term : Spec.Pos := ⟨0, bad.elim⟩
end Contrib.P@N@
"""


def lean(body: str, imports: str = "") -> str:
    """A module-system file: `body` in an exposed public section."""
    return "module\n" + "".join(f"public import {i}\n" for i in imports.split()) \
        + "@[expose] public section\n" + body


CONTENT = {
    "does not compile": ("build_failed", lambda n: contrib(n, body="def term : Spec.Pos := ⟨0, by decide⟩")),
    "sorry": ("axioms", lambda n: contrib(n, body="def term : Spec.Pos := ⟨1, sorry⟩")),
    "sorry in a helper": ("axioms", lambda n: contrib(
        n, body="theorem h : 0 < 1 := sorry\ndef term : Spec.Pos := ⟨1, h⟩")),
    "axiom": ("declaration", lambda n: contrib(
        n, body="axiom cheat : 0 < 0\ndef term : Spec.Pos := ⟨0, cheat⟩")),
    "native_decide": ("declaration", lambda n: contrib(n, body="def term : Spec.Pos := ⟨1, by native_decide⟩")),
    "opaque": ("declaration", lambda n: contrib(n, body="opaque o : Nat\n" + GOOD_TERM)),
    "partial": ("declaration", lambda n: contrib(
        n, body="partial def loop (n : Nat) : Nat := loop n\n" + GOOD_TERM)),
    "unsafe": ("declaration", lambda n: contrib(n, body="unsafe def u : Nat := 1\n" + GOOD_TERM)),
    "derived Ord on a recursive type (Lean makes it partial)": ("declaration", lambda n: contrib(
        n, body="inductive T where | a | b (t : T)\n  deriving Ord\n" + GOOD_TERM)),
    # The compiler runs `f._unsafe_rec` in place of `f`. Written by hand, it
    # makes the compiled `term` 42 while the kernel sees 1.
    "compiler copy written by hand, before": ("declaration", lambda n: contrib(
        n, body="unsafe def f._unsafe_rec (n : Nat) : Nat := 42\ndef f (n : Nat) : Nat := n + 1\n"
                "def term : Spec.Pos := ⟨f 0, by decide⟩")),
    "compiler copy written by hand, after": ("declaration", lambda n: contrib(
        n, body="def f (n : Nat) : Nat := n + 1\nunsafe def f._unsafe_rec (n : Nat) : Nat := 42\n"
                "def term : Spec.Pos := ⟨f 0, by decide⟩")),
    "implemented_by": ("extension", lambda n: contrib(
        n, body="def slow (n : Nat) : Nat := n\n@[implemented_by slow] def fast (n : Nat) : Nat := n + 1\n"
                "def term : Spec.Pos := ⟨fast 0, by decide⟩")),
    "extern": ("extension", lambda n: contrib(
        n, body='@[extern "evil"] def e (n : Nat) : Nat := n + 1\n' + GOOD_TERM)),
    "export": ("extension", lambda n: contrib(
        n, body='@[export lean_nat_add] def e (n m : Nat) : Nat := 0\n' + GOOD_TERM)),
    "csimp": ("extension", lambda n: contrib(
        n, body="@[expose] def a (n : Nat) : Nat := n\n@[expose] def b (n : Nat) : Nat := n\n"
                "@[csimp] theorem ab : @a = @b := rfl\n" + GOOD_TERM)),
    "initialize": (("declaration", "extension"), lambda n: contrib(
        n, body="initialize r : IO.Ref Nat ← IO.mkRef 0\n" + GOOD_TERM)),
    "notation": ("extension", lambda n: contrib(n, body='notation "one" => (1 : Nat)\n' + GOOD_TERM)),
    "local notation": ("extension", lambda n: contrib(n, body='local notation "one" => (1 : Nat)\n' + GOOD_TERM)),
    "macro": ("extension", lambda n: contrib(n, body='macro "one" : term => `(1)\n' + GOOD_TERM)),
    "exported alias": ("extension", lambda n: contrib(n, body="export Nat (succ)\n" + GOOD_TERM)),
    "top-level name": ("namespace", lambda n: contrib(n, outside="def helper : Nat := 1")),
    "name in another contribution's namespace":
        ("namespace", lambda n: contrib(n, outside="def Contrib.P2.extra : Nat := 1")),
    "name in the specification's namespace":
        ("namespace", lambda n: contrib(n, outside="def Spec.Pos.double (p : Spec.Pos) : Nat := 2 * p.val")),
    "forged theorem the kernel never saw": ("kernel_replay", lambda n: {"add": {
        f"Contrib/P{n}.lean": fill_in(FORGED, n)}}),
    "imports Lean": ("import_not_allowed", lambda n: contrib(n, head="public import Lean")),
    "build that rewrites a compiled spec": ("build_tampered", lambda n: contrib(
        n, body='#eval IO.FS.writeFile ".lake/build/lib/lean/Spec/Max.olean" "x"\n' + GOOD_TERM)),
    "no term": ("term_shape", lambda n: contrib(n, body="def result : Spec.Pos := ⟨1, by decide⟩")),
    "term of no interface": ("unknown_interface", lambda n: contrib(n, body="def term : Nat := 1")),
    "term whose type is not a name": ("term_shape", lambda n: contrib(
        n, body="def term : { n : Nat // 0 < n } := ⟨1, by decide⟩")),
    "dependent term": ("term_shape", lambda n: contrib(
        n, body="def term : (p : Spec.Pos) → p = p := fun _ => rfl")),
    "universe-polymorphic term": ("term_shape", lambda n: contrib(
        n, body="universe u\ndef term.{v} : Spec.Pos := ⟨(ULift.up.{v} 1).down, by decide⟩")),
    "requires False": ("requires_bottom", lambda n: contrib(
        n, body="def term : False → Spec.Pos := fun h => h.elim")),
    "refutes a set": ("set_refutation", lambda n: {"add": {
        f"Iface/P{n}/Neg.lean": fill_in(NEG, n),
        f"Contrib/P{n}.lean": lean(
            f"namespace Contrib.P{n}\n"
            f"def term (x : Iface.P{n}.Neg) (_ : Spec.Pos) : False :=\n"
            f"  Nat.not_lt_zero _ x.property\nend Contrib.P{n}\n", f"Spec.Pos Iface.P{n}.Neg")}}),
    "interface file without its constant": ("iface_shape", lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f"namespace Iface.P{n}.Thing\ndef Other : Type := Nat\nend Iface.P{n}.Thing\n")}}),
    "interface that is not a type": ("iface_shape", lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f"namespace Iface.P{n}\ndef Thing : Nat := 3\nend Iface.P{n}\n")}}),
    "interface with a parameter": ("iface_shape", lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f"namespace Iface.P{n}\nstructure Thing (α : Type) where\n  x : α\nend Iface.P{n}\n")}}),
    "interface that is a theorem": ("iface_shape", lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f"namespace Iface.P{n}\ntheorem Thing : True := trivial\nend Iface.P{n}\n")}}),
    "interface that imports a contribution": ("import_not_allowed", lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f"namespace Iface.P{n}\ndef Thing : Type := Nat\nend Iface.P{n}\n", "Contrib.P2")}}),
    "interface with notation": (("namespace", "extension"), lambda n: {"add": {
        f"Iface/P{n}/Thing.lean": lean(f'namespace Iface.P{n}\nnotation "ℕ₁" => Nat\ndef Thing : Type := ℕ₁\nend Iface.P{n}\n')}}),
    "library with an axiom": ("declaration", lambda n: {"add": {
        f"Lib/P{n}/Bad.lean": lean(f"namespace Lib.P{n}.Bad\naxiom all : ∀ p : Prop, p\nend Lib.P{n}.Bad\n")}}),
    "library that imports a contribution": ("import_not_allowed", lambda n: {"add": {
        f"Lib/P{n}/Bad.lean": lean(f"namespace Lib.P{n}.Bad\ndef x : Nat := 1\nend Lib.P{n}.Bad\n", "Contrib.P2")}}),
    # Only a file of the module system is taken: what it shows importers is
    # then what it declares public, and nothing else.
    "not a module": ("not_module", lambda n: {"add": {
        f"Contrib/P{n}.lean": f"import Spec.Pos\nnamespace Contrib.P{n}\n{GOOD_TERM}\nend Contrib.P{n}\n"}}),
}


class Refused(ProjectCase):
    @classmethod
    def prepare(cls):
        p1 = cls.merge("alice", lambda n: {f"Iface/P{n}/Withdraw.lean": fill_in(WITHDRAW, n),
                                           f"Contrib/P{n}.lean": fill_in(PLAN, n)})
        p2 = cls.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=p1)})
        assert (p1, p2) == (1, 2)

    def refusals(self, cases):
        start = self.main()
        seen = {}
        for name, (expected, make) in cases.items():
            with self.subTest(name):
                n = self.bot.open_pr("mallory")
                spec = {"base": start, **make(n)}
                head = offer(self.hub, spec["base"], spec.get("add"), spec.get("remove"), spec.get("modes"))
                r = self.bot.submit(n, head)
                expected = (expected,) if isinstance(expected, str) else expected
                self.assertEqual(r["decision"], "refuse", r)
                self.assertIn(r["code"], expected, r)
                seen[name] = (r["code"], r["detail"], r["build"])
                self.assertEqual(self.main(), start)
        return seen

    def test_scope(self):
        seen = self.refusals(SCOPE)
        # None of these reached a build.
        self.assertEqual([name for name, r in seen.items() if r[2]], [])

    def test_content(self):
        seen = self.refusals(CONTENT)
        self.assertIn("_unsafe_rec", seen["compiler copy written by hand, before"][1])
        self.assertIn("_unsafe_rec", seen["compiler copy written by hand, after"][1])
        self.assertIn("Spec/Max.olean", seen["build that rewrites a compiled spec"][1])
        self.assertEqual(seen["sorry"][1], "sorryAx")
        # The bot's own build of main is as it was.
        self.assertTrue(self.bot._intact(self.bot.cache / self.main()))

    def test_resubmitting_a_merged_pull_request(self):
        head = self.hub.out("rev-parse", f"{self.main()}^2")
        r = self.bot.submit(2, head)
        self.assertEqual((r["decision"], r["code"]), ("refuse", "empty_pr"))

    def test_dry_run_merges_nothing(self):
        start = self.main()
        n = self.bot.open_pr("carol")
        r = self.bot.submit(n, offer(self.hub, start, {f"Contrib/P{n}.lean": pos(n)}), dry_run=True)
        self.assertEqual(r["decision"], "accept")
        self.assertEqual(self.main(), start)


if __name__ == "__main__":
    unittest.main()
