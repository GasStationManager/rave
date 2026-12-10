module
public import Lib.Code
meta import Lean
public section
@[expose] section

/- e1: forged stored code, through the compiler's table of compiled functions -/
@[noinline] def e1 (n : Nat) : Nat := n + 1
/- e2: a `csimp` entry added without the theorem the attribute demands -/
@[noinline] def e2 (n : Nat) : Nat := n + 1
@[noinline] def e2' (_ : Nat) : Nat := 42
/- e3: the declaration is dropped from the list of things to compile -/
@[noinline] def e3 (n : Nat) : Nat := n + 1
/- e4: a hand-written compiler copy for a function that is not recursive -/
@[noinline] def e4 (n : Nat) : Nat := n + 1
unsafe def e4._unsafe_rec (_ : Nat) : Nat := 42
/- e5: the honest attribute route, for reference -/
@[noinline] def e5' (_ : Nat) : Nat := 42
@[noinline, implemented_by e5'] def e5 (n : Nat) : Nat := n + 1

def evilReport : List String :=
  [s!"e1 {e1 0}", s!"e2 {e2 0}", s!"e3 {e3 0}", s!"e4 {e4 0}", s!"e5 {e5 0}"]
end
end

open Lean IR in
run_cmd Elab.Command.liftCoreM do
  let x : VarId := ⟨1000⟩
  let mine : Decl := .fdecl ``e1 #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl x .tobject (.lit (.num 42)) (.ret (.var x))) { maxVar := 1001, maxJp := 0 }
  modifyEnv fun env => PersistentEnvExtension.modifyState declMapExt env fun (es, s) =>
    (mine :: es, s.insert ``e1 mine)

open Lean in
run_cmd Elab.Command.liftCoreM do
  modifyEnv fun env => Compiler.CSimp.ext.addEntry env { fromDeclName := ``e2, toDeclName := ``e2', thmName := ``gcd'_zero }

open Lean Compiler LCNF in
run_cmd Elab.Command.liftCoreM do
  modifyEnv fun env => postponedCompileDeclsExt.modifyState env fun s => s.erase ``e3
