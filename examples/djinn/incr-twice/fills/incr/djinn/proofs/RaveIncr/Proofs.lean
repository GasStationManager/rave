import Aeneas
import RaveIncr.Spec
import RaveIncr.Code.Funs
import RaveIncr.Vocab

open Aeneas Std Result
open RaveIncr.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveIncr.Proofs

theorem incr.unambiguous :
    ∀ (c_old : U32) («o₁» : U32) («o₂» : U32),
      incr_spec c_old «o₁» → incr_spec c_old «o₂» → o₁ = o₂ := by
  intro c_old o1 o2 h1 h2
  apply UScalar.eq_of_val_eq
  have := h1.2
  have := h2.2
  omega

theorem incr.impl_correct :
    ∀ (c : U32), incr_pre c →
      RaveIncr.spec.incr c ⦃ r => incr_spec c r ⦄ := by
  intro c h
  have hmax : c.val + (1#u32).val ≤ U32.max := by
    simp [incr_pre, U32.max, U32.numBits] at h ⊢
    omega
  unfold RaveIncr.spec.incr RaveIncr.solution.incr
  step*
  unfold incr_spec incr_pre at *
  refine ⟨h, ?_⟩
  exact_mod_cast r_post

end RaveIncr.Proofs
