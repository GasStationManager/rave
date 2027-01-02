/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import RaveDouble.Spec
import RaveDouble.Code.Funs
import RaveDouble.Vocab

open Aeneas Std Result
open RaveDouble.Spec
open Djinn.Vocab
-- as in Spec: `decide P` on a relation takes the classical instance
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveDouble.Proofs

/-! ## double -/

theorem double.unambiguous :
    ∀ (x : U32) («o₁» : U32) («o₂» : U32),
      double_spec x «o₁» → double_spec x «o₂» → o₁ = o₂ := by
  intro x o₁ o₂ h₁ h₂
  apply UScalar.eq_of_val_eq
  have := h₁.2
  have := h₂.2
  omega

/-! ## obligations added by a later `translate` (specification changed) -/

theorem double.impl_correct :
    ∀ (x : U32), double_pre x →
      RaveDouble.spec.double x ⦃ r => double_spec x r ⦄ := by
  intro x h
  have hmax : x.val + x.val ≤ U32.max := by
    simp [double_pre, U32.max, U32.numBits] at h ⊢
    exact_mod_cast h
  unfold RaveDouble.spec.double RaveDouble.solution.double RaveDouble.solution.add
  step*
  unfold double_spec double_pre at *
  refine ⟨h, ?_⟩
  exact_mod_cast r_post

end RaveDouble.Proofs
