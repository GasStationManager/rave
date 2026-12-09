/-! The same file with an equally valid fill (fill B: take the last).
Expected: ERROR at `uses_order` ("Not a definitional equality").
Replacing one verified fill by another broke a merged proof. -/
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

def pick : PickSpec := fun l h => ⟨l.getLast h, List.getLast_mem h⟩

theorem uses_order : (pick [1, 2] (by decide)).1 = 1 := rfl
