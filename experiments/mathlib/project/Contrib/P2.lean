module
public import Spec.SumSq
public import Mathlib.Tactic
@[expose] public section
namespace Contrib.P2
theorem six (n : Nat) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
def term : Spec.SumSq :=
  ⟨fun n => n * (n + 1) * (2 * n + 1) / 6, fun n => by
    show n * (n + 1) * (2 * n + 1) / 6 = _
    rw [← six]; simp⟩
end Contrib.P2
