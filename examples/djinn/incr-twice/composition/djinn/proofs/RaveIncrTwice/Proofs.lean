import Aeneas
import RaveIncrTwice.Spec
import RaveIncrTwice.Code.Funs
import RaveIncrTwice.Vocab

open Aeneas Std Result
open RaveIncrTwice.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveIncrTwice.Proofs

theorem incr_twice.unambiguous :
    ∀ (c_old : U32) («o₁» : U32) («o₂» : U32),
      incr_twice_spec c_old «o₁» → incr_twice_spec c_old «o₂» → o₁ = o₂ := by
  intro c_old o1 o2 h1 h2
  apply UScalar.eq_of_val_eq
  have := h1.2
  have := h2.2
  omega

theorem incr_twice.impl_correct :
    ∀ (c : U32), incr_twice_pre c →
      RaveIncrTwice.spec.incr_twice c ⦃ r => incr_twice_spec c r ⦄ := by
  intro c h
  have h1 : c.val + (1#u32).val ≤ U32.max := by
    simp [incr_twice_pre, U32.max, U32.numBits] at h ⊢
    omega
  unfold RaveIncrTwice.spec.incr_twice RaveIncrTwice.solution.incr_twice RaveIncrTwice.solution.incr
  step*
  have h2 : c1.val + (1#u32).val ≤ U32.max := by
    simp [incr_twice_pre, U32.max, U32.numBits] at h ⊢
    have := c1_post
    omega
  step*
  unfold incr_twice_spec incr_twice_pre at *
  refine ⟨h, ?_⟩
  have := c1_post
  have := r_post
  omega

end RaveIncrTwice.Proofs
