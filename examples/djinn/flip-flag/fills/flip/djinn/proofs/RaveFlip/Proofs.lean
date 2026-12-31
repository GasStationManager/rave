import Aeneas
import RaveFlip.Spec
import RaveFlip.Code.Funs
import RaveFlip.Vocab

open Aeneas Std Result
open RaveFlip.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveFlip.Proofs

theorem flip.unambiguous :
    ∀ (f_old : RaveFlip.spec.Flag) («o₁» : RaveFlip.spec.Flag) («o₂» : RaveFlip.spec.Flag),
      flip_spec f_old «o₁» → flip_spec f_old «o₂» → o₁ = o₂ := by
  intro f o1 o2 h1 h2
  cases f <;> simp [flip_spec, flip_pre] at h1 h2 <;> simp [h1, h2]

theorem flip.impl_correct :
    ∀ (f : RaveFlip.spec.Flag), flip_pre f →
      RaveFlip.spec.flip f ⦃ f' => flip_spec f f' ⦄ := by
  intro f h
  unfold RaveFlip.spec.flip RaveFlip.solution.flip
  cases f <;> simp [flip_spec, flip_pre]

end RaveFlip.Proofs
