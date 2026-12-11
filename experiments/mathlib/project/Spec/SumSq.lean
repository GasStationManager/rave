module
public import Mathlib.Algebra.BigOperators.Intervals

/-- A closed form for the sum of the first squares. -/
public structure Spec.SumSq where
  f : Nat → Nat
  spec : ∀ n, f n = ∑ i ∈ Finset.range (n + 1), i ^ 2
