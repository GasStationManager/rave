import Aeneas
import RaveSum.Spec
import RaveSum.Code.Funs
import RaveSum.Vocab

open Aeneas Std Result
open RaveSum.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 1000000

namespace RaveSum.Proofs

def prefixSum (v : List U32) (n : Nat) : Nat :=
  ((v.take n).map (fun x => x.val)).sum

theorem nat_sum_cast (v : List U32) :
    Int.ofNat (List.sum (List.map (fun x => UScalar.val x) v)) =
      List.sum (List.map (fun x => Int.ofNat (UScalar.val x)) v) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp

theorem prefixSum_length (v : List U32) :
    prefixSum v v.length = (v.map (fun x => x.val)).sum := by
  simp [prefixSum]

theorem prefixSum_succ (v : List U32) (n : Nat) (h : n < v.length) :
    prefixSum v (n + 1) = prefixSum v n + (v[n]'h).val := by
  unfold prefixSum
  have ht : v.take (n + 1) = v.take n ++ [v[n]'h] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    rfl
  rw [ht, List.map_append, List.sum_append]
  simp

theorem prefixSum_mono (v : List U32) {n m : Nat} (h : n ≤ m) :
    prefixSum v n ≤ prefixSum v m := by
  unfold prefixSum
  have ht : v.take m = v.take n ++ (v.drop n).take (m - n) := by
    calc
      v.take m = (v.take m).take n ++ (v.take m).drop n := (List.take_append_drop n _).symm
      _ = v.take n ++ (v.drop n).take (m - n) := by
        rw [List.take_take, Nat.min_eq_left h, List.drop_take]
  rw [ht, List.map_append, List.sum_append]
  omega

theorem sum.unambiguous :
    ∀ (v : List U32) («o₁» : U64) («o₂» : U64),
      sum_spec v «o₁» → sum_spec v «o₂» → o₁ = o₂ := by
  intro v o1 o2 h1 h2
  apply UScalar.eq_of_val_eq
  have := h1.2
  have := h2.2
  omega

theorem total_fits (v : List U32) (hpre : sum_pre v) :
    prefixSum v v.length ≤ U64.max := by
  have hcast := nat_sum_cast v
  have hlen := prefixSum_length v
  have hZ : Int.ofNat (prefixSum v v.length) ≤ 18446744073709551615 := by
    have hp : (List.map (fun x => Int.ofNat (UScalar.val x)) v).sum ≤ 18446744073709551615 := hpre
    rw [← hcast, ← hlen] at hp
    exact hp
  have hmax : (U64.max : Int) = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  have : Int.ofNat (prefixSum v v.length) ≤ Int.ofNat U64.max := by
    simpa [hmax] using hZ
  exact Int.ofNat_le.mp this

theorem sum_from_correct (v : Aeneas.Std.Slice U32) (i : Usize) (acc : U64)
    (hpre : sum_pre v.val) (hi : i.val ≤ v.val.length)
    (hacc : acc.val = prefixSum v.val i.val) :
    RaveSum.solution.sum_from v i acc ⦃ r =>
      Int.ofNat r.val = (List.map (fun x => Int.ofNat (UScalar.val x)) v.val).sum ⦄ := by
  generalize hd : v.val.length - i.val = d
  induction d using Nat.strong_induction_on generalizing i acc with
  | h d ih =>
    unfold RaveSum.solution.sum_from
    by_cases hge : i.val ≥ v.val.length
    · have heq : i = Slice.len v := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len_val]
        omega
      simp [heq]
      have hi' : i.val = v.val.length := by omega
      have hcast := nat_sum_cast v.val
      have hlen := prefixSum_length v.val
      rw [hacc, hi', hlen]
      -- the goal's Int sum is the cast of the Nat sum
      simpa [Int.ofNat_eq_natCast] using hcast
    · have hlt : i.val < v.val.length := Nat.lt_of_not_ge hge
      have hnot : ¬ i ≥ Slice.len v := by
        intro h
        have : i.val ≥ v.val.length := by
          simpa [Slice.len_val, UScalar.le_equiv] using h
        exact hge this
      simp [hnot]
      have hfit := total_fits v.val hpre
      have hbound : acc.val + (v.val[i.val]'hlt).val ≤ U64.max := by
        have hs := prefixSum_succ v.val i.val hlt
        have hm := prefixSum_mono v.val (Nat.succ_le_of_lt hlt)
        simp [Nat.succ_eq_add_one] at hs hm
        omega
      have hi1 : i.val + 1 ≤ Usize.max := by
        have hlen : v.val.length ≤ Usize.max := Slice.length_ineq v
        omega
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      have hi2 : i2.val = i.val + 1 := by scalar_tac
      have hi3 : i3.val = (v.val[i.val]'hlt).val := by rw [i3_post]
      have hi4 : i4.val = i3.val := by
        rw [i4_post, UScalar.cast_val_eq]
        have hlt32 : i3.val < 2 ^ 32 := i3.hmax
        have hbits : UScalarTy.U64.numBits = 64 := by simp [UScalarTy.numBits]
        rw [hbits]
        exact Nat.mod_eq_of_lt (by omega)
      have hadd : acc.val + i4.val ≤ U64.max := by omega
      step as ⟨i5, i5_post⟩
      have hi5 : i5.val = acc.val + i4.val := by scalar_tac
      have hacc' : i5.val = prefixSum v.val i2.val := by
        have hs := prefixSum_succ v.val i.val hlt
        rw [hi5, hi2, hacc, hi4, hi3]
        omega
      have hd' : v.val.length - i2.val < d := by omega
      exact ih (v.val.length - i2.val) hd' i2 i5 (by omega) hacc' rfl

theorem sum.impl_correct :
    ∀ (v : Aeneas.Std.Slice U32), sum_pre v.val →
      RaveSum.spec.sum v ⦃ r => sum_spec v.val r ⦄ := by
  intro v h
  unfold RaveSum.spec.sum RaveSum.solution.sum
  have h0 : (0#u64).val = prefixSum v.val 0 := by simp [prefixSum]
  have hr := sum_from_correct v 0#usize 0#u64 h (by simp) h0
  -- lift the recursive postcondition to the Djinn spec
  revert hr
  refine fun hr => ?_
  -- `spec_mono` keeps the `ok` result
  apply Aeneas.Std.WP.spec_mono hr
  intro r hsum
  refine ⟨h, ?_⟩
  -- hsum : Int.ofNat r.val = Int sum
  simpa using hsum

end RaveSum.Proofs
