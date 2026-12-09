/-! Runtime cost of the parametric form.
Expected: with `@[specialize]` on `iter`, the IR for `linked` calls a
generated first-order copy `iter._at_.linked.spec_0`, which calls `stepA`
directly. Remove the attribute and `linked` becomes
`iter (pap stepA._boxed) n x`: the fill is passed as a closure. -/
def Step : Type := (a : Nat) → {b : Nat // a ≤ b}

@[specialize] def iter (step : Step) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iter step n (step x).1

def stepA : Step := fun a => ⟨a + 1, Nat.le_succ a⟩

set_option trace.compiler.ir.result true in
def linked (n x : Nat) : Nat := iter stepA n x
