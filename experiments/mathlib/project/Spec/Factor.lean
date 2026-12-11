module
public import Mathlib.Data.Nat.Factors

/-- A factoring function: what it returns are primes, and they multiply to
the input. -/
public structure Spec.Factor where
  factors : Nat → List Nat
  prime : ∀ n p, p ∈ factors n → p.Prime
  prod : ∀ n, 0 < n → (factors n).prod = n
