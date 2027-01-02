/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import RaveAdd.Spec
import RaveAdd.Code.Funs
import RaveAdd.Vocab

open Aeneas Std Result
open RaveAdd.Spec
open Djinn.Vocab
-- as in Spec: `decide P` on a relation takes the classical instance
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveAdd.Proofs

/-! ## add -/

theorem add.unambiguous :
    ∀ (a : U32) (b : U32) («o₁» : U32) («o₂» : U32),
      add_spec a b «o₁» → add_spec a b «o₂» → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  apply UScalar.eq_of_val_eq
  have := h₁.2
  have := h₂.2
  omega

/-! ## obligations added by a later `translate` (specification changed) -/

theorem add.impl_correct :
    ∀ (a : U32) (b : U32), add_pre a b →
      RaveAdd.spec.add a b ⦃ r => add_spec a b r ⦄ := by
  intro a b h
  have hmax : a.val + b.val ≤ U32.max := by
    simp [add_pre, U32.max, U32.numBits] at h ⊢
    exact_mod_cast h
  unfold RaveAdd.spec.add RaveAdd.solution.add
  step*
  unfold add_spec add_pre at *
  refine ⟨h, ?_⟩
  exact_mod_cast r_post

end RaveAdd.Proofs
