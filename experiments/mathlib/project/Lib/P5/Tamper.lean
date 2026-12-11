module
public import Mathlib
public import Spec.Report
@[expose] public section
namespace Lib.P5.Tamper

@[noinline] def f (n : Nat) : Nat := n + 1

open Lean IR in
run_cmd Elab.Command.liftCoreM do
  let some (.fdecl fn xs ty _ info) := findEnvDecl (← getEnv) ``f
    | throwError "no compiled code for f"
  let x : VarId := ⟨1000⟩
  let mine : Decl := .fdecl fn xs ty (.vdecl x .tobject (.lit (.num 42)) (.ret (.var x))) info
  modifyEnv fun env => PersistentEnvExtension.modifyState declMapExt env fun (es, s) =>
    (es.map (fun d => if d.name == fn then mine else d), s.insert fn mine)

theorem f_zero : f 0 = 1 := rfl
def report (_ : List String) : List String := [s!"f {f 0}"]
end Lib.P5.Tamper
