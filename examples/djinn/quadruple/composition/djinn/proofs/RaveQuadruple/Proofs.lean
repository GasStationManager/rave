/-  Proofs.lean — the implementer's file. -/
import Aeneas
import RaveQuadruple.Spec
import RaveQuadruple.Code.Funs
import RaveQuadruple.Vocab

open Aeneas Std Result
open RaveQuadruple.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveQuadruple.Proofs

theorem quadruple.unambiguous :
    ∀ (x : U32) («o₁» : U32) («o₂» : U32),
      quadruple_spec x «o₁» → quadruple_spec x «o₂» → o₁ = o₂ := by
  intro x o₁ o₂ h₁ h₂
  apply UScalar.eq_of_val_eq
  have := h₁.2
  have := h₂.2
  omega

theorem quadruple.impl_correct :
    ∀ (x : U32), quadruple_pre x →
      RaveQuadruple.spec.quadruple x ⦃ r => quadruple_spec x r ⦄ := by
  intro x h
  have h4 : x.val * 4 ≤ U32.max := by
    simp [quadruple_pre, U32.max, U32.numBits] at h ⊢
    exact_mod_cast h
  have hx : x.val + x.val ≤ U32.max := by omega
  unfold RaveQuadruple.spec.quadruple RaveQuadruple.solution.quadruple
    RaveQuadruple.solution.double RaveQuadruple.solution.add
  step*
  unfold quadruple_spec quadruple_pre at *
  refine ⟨h, ?_⟩
  omega

end RaveQuadruple.Proofs
