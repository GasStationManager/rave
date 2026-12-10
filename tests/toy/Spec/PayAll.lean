module
public import Std.WP
public import Std.Tactic.Do
open Std.WP

/-- ROOT: pay every amount in a list out of a balance. A program together
with its Hoare triple. -/
public structure Spec.PayAll where
  payAll : List Nat → EStateM String Nat Unit
  spec : ∀ (xs : List Nat) (b : Nat), xs.sum ≤ b →
    ⦃ fun s => s = b ⦄ payAll xs ⦃ fun _ s' => s' = b - xs.sum; fun _ _ => False ⦄
