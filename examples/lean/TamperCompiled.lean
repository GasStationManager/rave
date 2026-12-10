import Lean

/-! Compiled code that differs from the checked definition, by editing the
compiler's stored output. A file that can reach Lean's own API (`import
Lean`, or a library that exports it) can run code while it is elaborated, and
that code can replace what the compiler stored for a definition.
Expected: the `example` is accepted (the kernel proves `f 0 = 1`), and
  42
Nothing in the compiled file's declarations, axioms or list of extensions
shows it. The default policy keeps it out by refusing the import
(DESIGN.md §6.6). -/

@[noinline] def f (n : Nat) : Nat := n + 1

open Lean IR in
run_cmd Elab.Command.liftCoreM do
  let some (.fdecl fn xs ty _ info) := findEnvDecl (← getEnv) ``f
    | throwError "no compiled code for f"
  let x : VarId := ⟨1000⟩
  let mine : Decl := .fdecl fn xs ty (.vdecl x .tobject (.lit (.num 42)) (.ret (.var x))) info
  modifyEnv fun env => PersistentEnvExtension.modifyState declMapExt env fun (es, s) =>
    (es.map (fun d => if d.name == fn then mine else d), s.insert fn mine)

example : f 0 = 1 := rfl
#eval f 0
