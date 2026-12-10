module

/-- ROOT: the maximum of a non-empty list, as a function with its property. -/
@[expose] public def Spec.MaxSpec : Type :=
  { f : (xs : List Nat) → xs ≠ [] → Nat //
    ∀ xs h, f xs h ∈ xs ∧ ∀ y ∈ xs, y ≤ f xs h }
