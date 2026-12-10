/-
An honest file. `f 0 = 1`, proved, no axioms.
-/
@[noinline] def f (n : Nat) : Nat := n + 1

theorem f_zero : f 0 = 1 := rfl
