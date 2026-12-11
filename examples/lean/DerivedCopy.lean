import Lean

/-! A runnable copy of a function defined by well-founded recursion, derived
from its checked term and from nothing else.

The term is `fix F`, where `F x rec` is the body with every recursive call
replaced by `rec y proof`, the proof showing that `y` is smaller than `x`.
The derived copy is `copy x := F x (fun y _ => copy y)`. It calls itself
exactly where `F` calls `rec`, so on smaller arguments only, and it returns
wherever the function is defined.

Expected: `(1021, 21, 1021, 21)`: the derived copies and the functions agree.
Not covered: structural recursion, whose term is built from `brecOn`. -/
open Lean Meta Elab Command

def gcd' (a b : Nat) : Nat := if _h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ack m 1
  | m+1, n+1 => ack m (ack (m+1) n)
termination_by m n => (m, n)

elab "derive_copy " f:ident : command => liftTermElabM do
  let n := f.getId
  let some (.defnInfo d) := (← getEnv).find? n | throwError "not a definition"
  let F := d.value.appArg!
  let copyName := n ++ `copy
  let copy := mkConst copyName (d.levelParams.map mkLevelParam)
  let body ← forallBoundedTelescope d.type (some 1) fun xs _ => do
    let Fx := mkApp F xs[0]!
    let recTy := (← whnf (← inferType Fx)).bindingDomain!
    let r ← forallTelescope recTy fun ys _ => mkLambdaFVars ys (mkApp copy ys[0]!)
    mkLambdaFVars xs (mkApp Fx r)
  addAndCompile <| .mutualDefnDecl [{ name := copyName, levelParams := d.levelParams, type := d.type,
                                      value := body, hints := .opaque, safety := .unsafe }]

derive_copy gcd'._unary
derive_copy ack._unary

#eval (ack._unary.copy ⟨3, 7⟩, gcd'._unary.copy ⟨1071, 462⟩, ack 3 7, gcd' 1071 462)
