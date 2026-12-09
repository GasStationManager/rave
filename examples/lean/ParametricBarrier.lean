/-! Parametric encoding: an open hole is a variable.
Expected: ERROR at `uses_order`. The leak of LeakFillA is rejected before any
fill exists, because nothing about `pick` beyond its type is available. -/
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

section
variable (pick : PickSpec)
theorem uses_order : (pick [1, 2] (by decide)).1 = 1 := rfl
end
