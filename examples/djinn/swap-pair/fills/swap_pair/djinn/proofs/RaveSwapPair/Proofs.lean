import Aeneas
import RaveSwapPair.Spec
import RaveSwapPair.Code.Funs
import RaveSwapPair.Vocab

open Aeneas Std Result
open RaveSwapPair.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveSwapPair.Proofs

theorem swap_pair.unambiguous :
    ∀ (p_old : RaveSwapPair.spec.Pair) («o₁» : RaveSwapPair.spec.Pair) («o₂» : RaveSwapPair.spec.Pair),
      swap_pair_spec p_old «o₁» → swap_pair_spec p_old «o₂» → o₁ = o₂ := by
  intro p o1 o2 h1 h2
  cases o1
  cases o2
  simp [swap_pair_spec] at h1 h2
  simp [h1, h2]

theorem swap_pair.impl_correct :
    ∀ (p : RaveSwapPair.spec.Pair), swap_pair_pre p →
      RaveSwapPair.spec.swap_pair p ⦃ p' => swap_pair_spec p p' ⦄ := by
  intro p h
  unfold RaveSwapPair.spec.swap_pair RaveSwapPair.solution.swap_pair
  step*
  simp [swap_pair_spec, swap_pair_pre]

end RaveSwapPair.Proofs
