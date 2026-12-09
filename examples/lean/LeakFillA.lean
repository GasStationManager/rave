/-! Sorry-host encoding after the hole is filled (fill A: take the head).
Expected: compiles; `'uses_order' does not depend on any axioms`.
`uses_order` rests on a fact `PickSpec` never promised. -/
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

def pick : PickSpec := fun l h => ⟨l.head h, List.head_mem h⟩

theorem uses_order : (pick [1, 2] (by decide)).1 = 1 := rfl
#print axioms uses_order
