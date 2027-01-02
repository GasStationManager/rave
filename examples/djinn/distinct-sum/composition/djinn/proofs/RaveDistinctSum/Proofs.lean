import Aeneas
import RaveDistinctSum.Spec
import RaveDistinctSum.Code.Funs
import RaveDistinctSum.Vocab

open Aeneas Std Result
open RaveDistinctSum.Spec
open Djinn.Vocab
open scoped Classical

set_option maxHeartbeats 4000000

namespace RaveDistinctSum.Proofs

theorem nodup.wf :
    ∀ (v : List U32), nodup_spec v →
      ∀ i : ℤ, 0 ≤ i → i < (v.length : ℤ) → ∀ j : ℤ, 0 ≤ j → j < (v.length : ℤ) → i ≠ j →
        (0 ≤ i ∧ i < (v.length : ℤ)) ∧ (0 ≤ j ∧ j < (v.length : ℤ)) := by
  intro v _ 
  intros
  omega

theorem deduped.wf :
    ∀ (list : List U32) (t : List U32), deduped_spec list t →
      (∀ i : ℤ, 0 ≤ i → i < (t.length : ℤ) → ∀ j : ℤ, 0 ≤ j → j < (list.length : ℤ) → (0 ≤ j ∧ j < (list.length : ℤ)) ∧ (0 ≤ i ∧ i < (t.length : ℤ))) ∧
      (∀ i : ℤ, 0 ≤ i → i < (t.length : ℤ) → ∀ j : ℤ, 0 ≤ j → j < (list.length : ℤ) → ∀ k : ℤ, 0 ≤ k → k < j → (0 ≤ k ∧ k < (list.length : ℤ)) ∧ (0 ≤ i ∧ i < (t.length : ℤ))) ∧
      (∀ i : ℤ, 0 ≤ i → i < (t.length : ℤ) → ∀ j : ℤ, 0 ≤ j → j < (list.length : ℤ) → ∀ p : ℤ, 0 ≤ p → p < i → ∀ q : ℤ, 0 ≤ q → q < j → (0 ≤ q ∧ q < (list.length : ℤ)) ∧ (0 ≤ p ∧ p < (t.length : ℤ))) := by
  intro list t _
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

def sumFits (v : List U32) : Prop :=
  (v.map (fun x => (x.val : ℤ))).sum ≤ 18446744073709551615


theorem get_bang (xs : List U32) (i : Nat) (h : i < xs.length) :
    xs[i]! = xs[i]'h := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Append `x` unless it is already present. -/
def pushNew (acc : List U32) (x : U32) : List U32 :=
  if x ∈ acc then acc else acc ++ [x]

/-- First-occurrence dedup of the first `n` elements. -/
def canonPrefix (v : List U32) (n : Nat) : List U32 :=
  (v.take n).foldl pushNew []

def canon (v : List U32) : List U32 :=
  canonPrefix v v.length

theorem pushNew_nodup (acc : List U32) (x : U32) (h : acc.Nodup) :
    (pushNew acc x).Nodup := by
  unfold pushNew
  split
  · exact h
  · rename_i hx
    refine List.nodup_append.mpr ⟨h, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    intro eq
    exact hx (eq ▸ ha)

theorem pushNew_mem (acc : List U32) (x z : U32) :
    z ∈ pushNew acc x ↔ z ∈ acc ∨ z = x := by
  unfold pushNew
  split
  · constructor
    · intro hz; exact Or.inl hz
    · intro hz
      cases hz with
      | inl h => exact h
      | inr h => exact h ▸ ‹x ∈ acc›
  · simp [List.mem_append]

theorem fold_nodup (xs : List U32) (acc : List U32) (h : acc.Nodup) :
    (xs.foldl pushNew acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons y ys ih =>
    exact ih (pushNew acc y) (pushNew_nodup acc y h)

theorem fold_mem (xs : List U32) (acc : List U32) (z : U32) :
    z ∈ xs.foldl pushNew acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih, pushNew_mem]
    constructor
    · intro h
      cases h with
      | inl h =>
        cases h with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (by simp [h])
      | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
    · intro h
      cases h with
      | inl h => exact Or.inl (Or.inl h)
      | inr h =>
        cases h with
        | head => exact Or.inl (Or.inr rfl)
        | tail _ h => exact Or.inr h

theorem canonPrefix_zero (v : List U32) : canonPrefix v 0 = [] := by
  simp [canonPrefix]

theorem canonPrefix_succ (v : List U32) (n : Nat) (h : n < v.length) :
    canonPrefix v (n + 1) = pushNew (canonPrefix v n) (v[n]'h) := by
  unfold canonPrefix
  have ht : v.take (n + 1) = v.take n ++ [v[n]'h] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    rfl
  rw [ht, List.foldl_append]
  simp

theorem canonPrefix_nodup (v : List U32) (n : Nat) : (canonPrefix v n).Nodup :=
  fold_nodup _ _ List.nodup_nil

theorem canonPrefix_mem (v : List U32) (n : Nat) (z : U32) :
    z ∈ canonPrefix v n ↔ z ∈ v.take n := by
  unfold canonPrefix
  rw [fold_mem]
  simp

theorem canon_nodup (v : List U32) : (canon v).Nodup :=
  canonPrefix_nodup v v.length

theorem canon_mem (v : List U32) (z : U32) : z ∈ canon v ↔ z ∈ v := by
  simpa [canon, List.take_length] using canonPrefix_mem v v.length z

/-- The first index of `z` in `v`, if any. -/
def firstIdx (v : List U32) (z : U32) : Nat :=
  v.findIdx (fun y => y == z)

theorem firstIdx_lt (v : List U32) (z : U32) (h : z ∈ v) : firstIdx v z < v.length := by
  unfold firstIdx
  exact (List.findIdx_lt_length_of_exists ⟨_, h, by simp⟩)

theorem firstIdx_get (v : List U32) (z : U32) (h : z ∈ v) :
    v[firstIdx v z]'(firstIdx_lt v z h) = z := by
  have hpred := List.findIdx_getElem (xs := v) (p := fun y => y == z)
    (w := firstIdx_lt v z h)
  have heq : v[List.findIdx (fun y => y == z) v]'(firstIdx_lt v z h) = z :=
    eq_of_beq hpred
  unfold firstIdx
  exact heq

theorem firstIdx_before (v : List U32) (z : U32) (k : Nat)
    (hk : k < firstIdx v z) (hlt : k < v.length) : v[k]'hlt ≠ z := by
  have hfalse : (v[k]'hlt == z) = false :=
    List.not_of_lt_findIdx (p := fun y => y == z) (by simpa [firstIdx] using hk)
  intro eq
  simp [eq] at hfalse

theorem mem_take_of_firstIdx_lt (v : List U32) (z : U32) (n : Nat)
    (hz : z ∈ v) (h : firstIdx v z < n) : z ∈ v.take n := by
  have hlt := firstIdx_lt v z hz
  have htake : firstIdx v z < (v.take n).length := by
    simp [List.length_take]
    omega
  have hget := firstIdx_get v z hz
  have heq : (v.take n)[firstIdx v z]'htake = z := by
    rw [List.getElem_take]
    exact hget
  exact heq ▸ List.getElem_mem htake

theorem firstIdx_lt_of_mem_take (v : List U32) (z : U32) (n : Nat)
    (h : z ∈ v.take n) : firstIdx v z < n := by
  have hz : z ∈ v := List.mem_of_mem_take h
  have hlt := firstIdx_lt v z hz
  by_contra hge
  have hn : n ≤ firstIdx v z := Nat.le_of_not_gt hge
  -- some index < n holds z, so the first index is < n
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp h
  have hk' : k < v.length := Nat.lt_of_lt_of_le hk (by simp [List.length_take])
  have heq : v[k]'hk' = z := by
    rw [← List.getElem_take (h := hk)]
    exact hkz
  have hfirst : firstIdx v z ≤ k := by
    by_contra hgt
    have hklt : k < firstIdx v z := Nat.lt_of_not_ge hgt
    exact firstIdx_before v z k hklt hk' heq
  have hk_n : k < n := Nat.lt_of_lt_of_le hk (by simp [List.length_take])
  omega

theorem canonPrefix_stable (v : List U32) (n : Nat) (h : v.length ≤ n) :
    canonPrefix v n = canon v := by
  unfold canon canonPrefix
  rw [List.take_of_length_le h, List.take_length]

theorem canonPrefix_sorted (v : List U32) (n : Nat) :
    ∀ i k (hi : i < (canonPrefix v n).length) (hk : k < (canonPrefix v n).length),
      i < k →
      firstIdx v ((canonPrefix v n)[i]'hi) < firstIdx v ((canonPrefix v n)[k]'hk) := by
  induction n with
  | zero =>
    intro i k hi
    simp [canonPrefix_zero] at hi
  | succ n ih =>
    intro i k hi hk hik
    by_cases hn : n < v.length
    · have hstep := canonPrefix_succ v n hn
      by_cases hin : (v[n]'hn) ∈ canonPrefix v n
      · have heq : canonPrefix v (n + 1) = canonPrefix v n := by
          rw [hstep]
          simp [pushNew, hin]
        -- rewrite the indices onto the previous prefix
        have hi' : i < (canonPrefix v n).length := by simpa [heq] using hi
        have hk' : k < (canonPrefix v n).length := by simpa [heq] using hk
        have := ih i k hi' hk' hik
        simpa [heq] using this
      · have heq : canonPrefix v (n + 1) = canonPrefix v n ++ [v[n]'hn] := by
          rw [hstep]
          simp [pushNew, hin]
        have hlen : (canonPrefix v n).length + 1 = (canonPrefix v (n + 1)).length := by
          simp [heq]
        by_cases hkold : k < (canonPrefix v n).length
        · have hiold : i < (canonPrefix v n).length := Nat.lt_trans hik hkold
          have hgeti : (canonPrefix v (n + 1))[i]'hi = (canonPrefix v n)[i]'hiold := by
            simp [heq, List.getElem_append, hiold]
          have hgetk : (canonPrefix v (n + 1))[k]'hk = (canonPrefix v n)[k]'hkold := by
            simp [heq, List.getElem_append, hkold]
          simpa [hgeti, hgetk] using ih i k hiold hkold hik
        · -- k is the new last index
          have hk_last : k = (canonPrefix v n).length := by
            have : k < (canonPrefix v n).length + 1 := by simpa [hlen] using hk
            omega
          have hnew : (canonPrefix v (n + 1))[k]'hk = v[n]'hn := by
            simp [heq, hk_last]
          have hiold : i < (canonPrefix v n).length := by omega
          have hgeti : (canonPrefix v (n + 1))[i]'hi = (canonPrefix v n)[i]'hiold := by
            simp [heq, List.getElem_append, hiold]
          have hmem : (canonPrefix v n)[i]'hiold ∈ canonPrefix v n := List.getElem_mem hiold
          have htake : (canonPrefix v n)[i]'hiold ∈ v.take n :=
            (canonPrefix_mem v n _).mp hmem
          have hfirst : firstIdx v ((canonPrefix v n)[i]'hiold) < n :=
            firstIdx_lt_of_mem_take v _ n htake
          have hnot : (v[n]'hn) ∉ v.take n := by
            intro ht
            exact hin ((canonPrefix_mem v n _).mpr ht)
          have hidx : firstIdx v (v[n]'hn) = n := by
            have hz : v[n]'hn ∈ v := List.getElem_mem hn
            have hle : firstIdx v (v[n]'hn) ≤ n := by
              by_contra hgt
              have : n < firstIdx v (v[n]'hn) := Nat.lt_of_not_ge hgt
              exact firstIdx_before v _ n this hn rfl
            have hge : n ≤ firstIdx v (v[n]'hn) := by
              by_contra hlt
              exact hnot (mem_take_of_firstIdx_lt v _ n hz (Nat.lt_of_not_ge hlt))
            omega
          simpa [hgeti, hnew, hidx] using hfirst
    · have heq : canonPrefix v (n + 1) = canonPrefix v n := by
        have : v.length ≤ n := Nat.le_of_not_gt hn
        rw [canonPrefix_stable v (n + 1) (by omega), canonPrefix_stable v n this]
      have hi' : i < (canonPrefix v n).length := by simpa [heq] using hi
      have hk' : k < (canonPrefix v n).length := by simpa [heq] using hk
      simpa [heq] using ih i k hi' hk' hik

theorem canon_sorted (v : List U32) :
    ∀ i k (hi : i < (canon v).length) (hk : k < (canon v).length),
      i < k → firstIdx v ((canon v)[i]'hi) < firstIdx v ((canon v)[k]'hk) :=
  canonPrefix_sorted v v.length

theorem nodup_get (t : List U32) (h : t.Nodup) (i j : Nat)
    (hi : i < t.length) (hj : j < t.length) (hne : i ≠ j) : t[i]'hi ≠ t[j]'hj := by
  intro eq
  exact hne ((List.Nodup.getElem_inj h).mp eq)

theorem spec_nodup (v t : List U32) (h : deduped_spec v t) : t.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr ?_
  intro a b hab
  by_contra hne
  have hnd := h.2.1.2
  have := hnd a.val (by omega) (by simp) b.val (by omega) (by simp)
    (by intro eq; exact hne (Fin.ext (by omega)))
  apply this
  have ha : (a.val : ℤ).toNat = a.val := by omega
  have hb : (b.val : ℤ).toNat = b.val := by omega
  simpa [ha, hb, get_bang t a.val a.isLt, get_bang t b.val b.isLt] using hab

theorem spec_sorted (v t : List U32) (h : deduped_spec v t) :
    ∀ i k (hi : i < t.length) (hk : k < t.length), i < k →
      firstIdx v (t[i]'hi) < firstIdx v (t[k]'hk) := by
  intro i k hi hk hik
  obtain ⟨j, hj0, hjlt, hget, hfirst, hprev⟩ :=
    h.2.2.2.2 (k : ℤ) (by omega) (by simpa)
  obtain ⟨q, hq0, hqlt, hqget⟩ := hprev (i : ℤ) (by omega) (by omega)
  have hjn : j.toNat < v.length := by omega
  have hqn : q.toNat < v.length := by omega
  have hkget : v[j.toNat]'hjn = t[k]'hk := by
    have h1 := get_bang v j.toNat hjn
    have h2 := get_bang t k hk
    have hk' : (k : ℤ).toNat = k := by omega
    calc
      v[j.toNat]'hjn = v[j.toNat]! := h1.symm
      _ = t[(k : ℤ).toNat]! := hget
      _ = t[k]! := by rw [hk']
      _ = t[k]'hk := h2
  have hqget' : v[q.toNat]'hqn = t[i]'hi := by
    have h1 := get_bang v q.toNat hqn
    have h2 := get_bang t i hi
    have hi' : (i : ℤ).toNat = i := by omega
    calc
      v[q.toNat]'hqn = v[q.toNat]! := h1.symm
      _ = t[(i : ℤ).toNat]! := hqget
      _ = t[i]! := by rw [hi']
      _ = t[i]'hi := h2
  have hmemk : t[k]'hk ∈ v := by
    rw [← hkget]
    exact List.getElem_mem hjn
  have hmemi : t[i]'hi ∈ v := by
    rw [← hqget']
    exact List.getElem_mem hqn
  have hfk : firstIdx v (t[k]'hk) = j.toNat := by
    have hle : firstIdx v (t[k]'hk) ≤ j.toNat := by
      by_contra hgt
      have : j.toNat < firstIdx v (t[k]'hk) := Nat.lt_of_not_ge hgt
      exact firstIdx_before v _ j.toNat this hjn hkget
    have hge : j.toNat ≤ firstIdx v (t[k]'hk) := by
      by_contra hlt
      have hlt' : firstIdx v (t[k]'hk) < j.toNat := Nat.lt_of_not_ge hlt
      have hidx := firstIdx_get v (t[k]'hk) hmemk
      have hne := hfirst (firstIdx v (t[k]'hk) : ℤ) (by omega) (by omega)
      have hbang : v[(firstIdx v (t[k]'hk) : ℤ).toNat]! = t[(k : ℤ).toNat]! := by
        have hf : (firstIdx v (t[k]'hk) : ℤ).toNat = firstIdx v (t[k]'hk) := by omega
        have hk' : (k : ℤ).toNat = k := by omega
        rw [hf, hk', get_bang v _ (firstIdx_lt v _ hmemk), get_bang t k hk]
        exact hidx
      exact hne hbang
    omega
  have hfi : firstIdx v (t[i]'hi) ≤ q.toNat := by
    by_contra hgt
    have : q.toNat < firstIdx v (t[i]'hi) := Nat.lt_of_not_ge hgt
    exact firstIdx_before v _ q.toNat this hqn hqget'
  have hqj : q.toNat < j.toNat := by omega
  omega

theorem same_members_sorted_eq (v t1 t2 : List U32)
    (hn1 : t1.Nodup) (hn2 : t2.Nodup)
    (hm : ∀ z, z ∈ t1 ↔ z ∈ t2)
    (hs1 : ∀ i k (hi : i < t1.length) (hk : k < t1.length), i < k →
      firstIdx v (t1[i]'hi) < firstIdx v (t1[k]'hk))
    (hs2 : ∀ i k (hi : i < t2.length) (hk : k < t2.length), i < k →
      firstIdx v (t2[i]'hi) < firstIdx v (t2[k]'hk))
    (hv1 : ∀ z, z ∈ t1 → z ∈ v) :
    t1 = t2 := by
  induction t1 generalizing t2 with
  | nil =>
    cases t2 with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List U32) := (hm b).mpr (by simp)
      simp at this
  | cons a xs ih =>
    cases t2 with
    | nil =>
      have : a ∈ ([] : List U32) := (hm a).mp (by simp)
      simp at this
    | cons b bs =>
      have ha_v : a ∈ v := hv1 a (by simp)
      have hb_t1 : b ∈ a :: xs := (hm b).mpr (by simp)
      have ha_t2 : a ∈ b :: bs := (hm a).mp (by simp)
      have hb_v : b ∈ v := hv1 b hb_t1
      -- heads are the unique minimal first index
      have hmin1 : ∀ z, z ∈ a :: xs → firstIdx v a ≤ firstIdx v z := by
        intro z hz
        by_cases hza : z = a
        · simp [hza]
        · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
          have hkpos : 0 < k := by
            by_contra h0
            have : k = 0 := by omega
            subst this
            exact hza (by simpa using hkz.symm)
          have := hs1 0 k (by simp) hk hkpos
          simpa [hkz] using Nat.le_of_lt this
      have hmin2 : ∀ z, z ∈ b :: bs → firstIdx v b ≤ firstIdx v z := by
        intro z hz
        by_cases hzb : z = b
        · simp [hzb]
        · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
          have hkpos : 0 < k := by
            by_contra h0
            have : k = 0 := by omega
            subst this
            exact hzb (by simpa using hkz.symm)
          have := hs2 0 k (by simp) hk hkpos
          simpa [hkz] using Nat.le_of_lt this
      have hab : a = b := by
        have h1 : firstIdx v a ≤ firstIdx v b := hmin1 b hb_t1
        have h2 : firstIdx v b ≤ firstIdx v a := hmin2 a ha_t2
        have : firstIdx v a = firstIdx v b := by omega
        have hae := firstIdx_get v a ha_v
        have hbe := firstIdx_get v b hb_v
        -- both equal the value at the same first index
        calc
          a = v[firstIdx v a]'(firstIdx_lt v a ha_v) := hae.symm
          _ = v[firstIdx v b]'(firstIdx_lt v b hb_v) := by simp [this]
          _ = b := hbe
      subst hab
      have htail : ∀ z, z ∈ xs ↔ z ∈ bs := by
        intro z
        constructor
        · intro hz
          have : z ∈ a :: bs := (hm z).mp (List.mem_cons_of_mem _ hz)
          cases this with
          | head =>
            exact ((List.nodup_cons.mp hn1).1 hz).elim
          | tail _ h => exact h
        · intro hz
          have : z ∈ a :: xs := (hm z).mpr (List.mem_cons_of_mem _ hz)
          cases this with
          | head =>
            exact ((List.nodup_cons.mp hn2).1 hz).elim
          | tail _ h => exact h
      have hs1' : ∀ i k (hi : i < xs.length) (hk : k < xs.length), i < k →
          firstIdx v (xs[i]'hi) < firstIdx v (xs[k]'hk) := by
        intro i k hi hk hik
        have := hs1 (i + 1) (k + 1) (by simp; omega) (by simp; omega) (by omega)
        simpa using this
      have hs2' : ∀ i k (hi : i < bs.length) (hk : k < bs.length), i < k →
          firstIdx v (bs[i]'hi) < firstIdx v (bs[k]'hk) := by
        intro i k hi hk hik
        have := hs2 (i + 1) (k + 1) (by simp; omega) (by simp; omega) (by omega)
        simpa using this
      have hv1' : ∀ z, z ∈ xs → z ∈ v := fun z hz => hv1 z (List.mem_cons_of_mem _ hz)
      have := ih bs (List.nodup_cons.mp hn1).2 (List.nodup_cons.mp hn2).2 htail hs1' hs2' hv1'
      simp [this]

theorem canon_in_v (v : List U32) (z : U32) (h : z ∈ canon v) : z ∈ v :=
  (canon_mem v z).mp h

theorem deduped_eq_canon (v t : List U32) (h : deduped_spec v t) : t = canon v := by
  refine same_members_sorted_eq v t (canon v) (spec_nodup v t h) (canon_nodup v) ?_
    (spec_sorted v t h) (canon_sorted v) ?_
  · intro z
    constructor
    · intro hz
      exact (canon_mem v z).mpr (h.2.2.2.1 z hz)
    · intro hz
      exact h.2.2.1 z ((canon_mem v z).mp hz)
  · intro z hz
    exact h.2.2.2.1 z hz

theorem canon_spec (v : List U32) : deduped_spec v (canon v) := by
  refine ⟨trivial, ⟨trivial, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi0 hilt j hj0 hjlt hij
    have hi : i.toNat < (canon v).length := by omega
    have hj : j.toNat < (canon v).length := by omega
    have hne : i.toNat ≠ j.toNat := by omega
    have := nodup_get (canon v) (canon_nodup v) i.toNat j.toNat hi hj hne
    rw [get_bang (canon v) i.toNat hi, get_bang (canon v) j.toNat hj]
    exact this
  · intro z hz
    exact (canon_mem v z).mpr hz
  · intro z hz
    exact (canon_mem v z).mp hz
  · intro i hi0 hilt
    have hi : i.toNat < (canon v).length := by omega
    let z := (canon v)[i.toNat]'hi
    have hzv : z ∈ v := canon_in_v v z (List.getElem_mem hi)
    have hlt := firstIdx_lt v z hzv
    refine ⟨(firstIdx v z : ℤ), by omega, by omega, ?_, ?_, ?_⟩
    · have hget := firstIdx_get v z hzv
      have ht : (canon v)[(i : ℤ).toNat]! = z := by
        have : (i : ℤ).toNat = i.toNat := by omega
        rw [this, get_bang (canon v) i.toNat hi]
      have hv : v[(firstIdx v z : ℤ).toNat]! = z := by
        have : (firstIdx v z : ℤ).toNat = firstIdx v z := by omega
        rw [this, get_bang v _ hlt]
        exact hget
      rw [hv, ht]
    · intro k hk0 hklt
      have hk : k.toNat < v.length := by omega
      have hne := firstIdx_before v z k.toNat (by omega) hk
      have hv : v[k.toNat]! = v[k.toNat]'hk := get_bang v k.toNat hk
      have ht : (canon v)[(i : ℤ).toNat]! = z := by
        rw [get_bang (canon v) i.toNat hi]
      rw [hv, ht]
      exact hne
    · intro p hp0 hplt
      have hp : p.toNat < (canon v).length := by omega
      have hsorted := canon_sorted v p.toNat i.toNat hp hi (by omega)
      let zp := (canon v)[p.toNat]'hp
      have hzpv : zp ∈ v := canon_in_v v zp (List.getElem_mem hp)
      have hfp := firstIdx_lt v zp hzpv
      have hltz : firstIdx v zp < firstIdx v z := by
        simpa [zp, z] using hsorted
      refine ⟨(firstIdx v zp : ℤ), by omega, by omega, ?_⟩
      have hget := firstIdx_get v zp hzpv
      have hv : v[(firstIdx v zp : ℤ).toNat]! = zp := by
        have : (firstIdx v zp : ℤ).toNat = firstIdx v zp := by omega
        rw [this, get_bang v _ hfp]
        exact hget
      have ht : (canon v)[(p : ℤ).toNat]! = zp := by
        have : (p : ℤ).toNat = p.toNat := by omega
        rw [this, get_bang (canon v) p.toNat hp]
      rw [hv, ht]

theorem mem_take_succ (v : List U32) (n : Nat) (hn : n < v.length) (x : U32) :
    x ∈ v.take (n + 1) ↔ x ∈ v.take n ∨ v[n]'hn = x := by
  have ht : v.take (n + 1) = v.take n ++ [v[n]'hn] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hn]
    rfl
  rw [ht, List.mem_append]
  simp [eq_comm]

theorem contains_from_correct (v : Aeneas.Std.Slice U32) (n : Usize) (x : U32)
    (hn : n.val ≤ v.val.length) :
    RaveDistinctSum.solution.contains_from v n x ⦃ b =>
      b = true ↔ x ∈ v.val.take n.val ⦄ := by
  generalize hd : n.val = d
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    subst hd
    unfold RaveDistinctSum.solution.contains_from
    by_cases hz : n.val = 0
    · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by simp [hz])
      simp [hn0, hz]
    · have hnz : ¬ n = 0#usize := by
        intro h
        apply hz
        simp [h]
      simp [hnz]
      have hpos : 0 < n.val := Nat.pos_of_ne_zero hz
      step as ⟨i, i_post⟩
      have hi : i.val = n.val - 1 := by scalar_tac
      have hbound : i.val < v.val.length := by omega
      step as ⟨i1, i1_post⟩
      have hn' : n.val - 1 < v.val.length := by omega
      have hsucc : n.val - 1 + 1 = n.val := by omega
      by_cases heq : i1 = x
      · simp [heq]
        have hlast : v.val[n.val - 1]'hn' = x := by
          have : i1 = v.val[i.val]'hbound := i1_post
          simpa [hi] using this.symm.trans heq
        have hmem : x ∈ v.val.take n.val := by
          have := (mem_take_succ v.val (n.val - 1) hn' x).mpr (Or.inr hlast)
          simpa [hsucc] using this
        simp [hmem]
      · simp [heq]
        have hd' : i.val < n.val := by omega
        have ih' := ih i.val hd' i (by omega) rfl
        apply Aeneas.Std.WP.spec_mono ih'
        intro b hb
        have hlast : v.val[n.val - 1]'hn' ≠ x := by
          have : i1 = v.val[i.val]'hbound := i1_post
          intro eq
          apply heq
          simpa [hi, eq] using this
        constructor
        · intro hbtrue
          have htake : x ∈ v.val.take (n.val - 1) := by
            simpa [hi] using hb.mp hbtrue
          have := (mem_take_succ v.val (n.val - 1) hn' x).mpr (Or.inl htake)
          simpa [hsucc] using this
        · intro hmem
          have htake : x ∈ v.val.take (n.val - 1) := by
            have hsuccMem : x ∈ v.val.take (n.val - 1 + 1) := by
              simpa [hsucc] using hmem
            have hcases := (mem_take_succ v.val (n.val - 1) hn' x).mp hsuccMem
            cases hcases with
            | inl h => exact h
            | inr h => exact (hlast h).elim
          exact hb.mpr (by simpa [hi] using htake)

theorem pushNew_length_le (acc : List U32) (x : U32) :
    (pushNew acc x).length ≤ acc.length + 1 := by
  unfold pushNew
  split <;> simp

theorem canonPrefix_length_le (v : List U32) (n : Nat) :
    (canonPrefix v n).length ≤ n := by
  induction n with
  | zero => simp [canonPrefix_zero]
  | succ n ih =>
    by_cases hn : n < v.length
    · rw [canonPrefix_succ v n hn]
      have := pushNew_length_le (canonPrefix v n) (v[n]'hn)
      omega
    · have : v.length ≤ n := Nat.le_of_not_gt hn
      rw [canonPrefix_stable v (n + 1) (by omega)]
      have hlen : (canon v).length ≤ v.length := by
        have hsub : ∀ z, z ∈ canon v → z ∈ v := fun z hz => (canon_mem v z).mp hz
        exact (List.Nodup.length_le_of_subset (canon_nodup v) hsub)
      omega

theorem dedup_to_correct (v : Aeneas.Std.Slice U32) (n : Usize)
    (hn : n.val ≤ v.val.length) :
    RaveDistinctSum.solution.dedup_to v n ⦃ r => r.val = canonPrefix v.val n.val ⦄ := by
  generalize hd : n.val = d
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    subst hd
    unfold RaveDistinctSum.solution.dedup_to
    by_cases hz : n.val = 0
    · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by simp [hz])
      simp [hn0, hz, canonPrefix_zero]
    · have hnz : ¬ n = 0#usize := by
        intro h
        apply hz
        simp [h]
      simp [hnz]
      step as ⟨i, i_post⟩
      have hi : i.val = n.val - 1 := by scalar_tac
      have hd' : i.val < n.val := by omega
      have ih' := ih i.val hd' i (by omega) rfl
      -- bind the recursive result
      apply Aeneas.Std.WP.spec_bind ih'
      intro prev hprev
      have hbound : i.val < v.val.length := by omega
      step as ⟨x, x_post⟩
      have hx : x = v.val[i.val]'hbound := x_post
      -- deref and len are pure
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.len]
      have hlen : (↑(alloc.vec.Vec.len prev) : Nat) = prev.val.length := by
        simp [alloc.vec.Vec.len_val]
      have hslice : (alloc.vec.Vec.deref prev).val = prev.val := by
        simp [alloc.vec.Vec.deref]
      have hprev_len : prev.val.length ≤ i.val := by
        rw [hprev]
        exact canonPrefix_length_le v.val i.val
      have hcontains := contains_from_correct (alloc.vec.Vec.deref prev)
        (alloc.vec.Vec.len prev) x (by
          simp [hslice, hlen])
      apply Aeneas.Std.WP.spec_bind hcontains
      intro b hb
      have hmem : b = true ↔ x ∈ prev.val := by
        constructor
        · intro ht
          have : x ∈ (alloc.vec.Vec.deref prev).val.take (alloc.vec.Vec.len prev).val :=
            hb.mp ht
          simpa [hslice, hlen] using this
        · intro hm
          apply hb.mpr
          simpa [hslice, hlen] using hm
      have hstep : canonPrefix v.val n.val =
          pushNew (canonPrefix v.val i.val) (v.val[i.val]'hbound) := by
        have : i.val + 1 = n.val := by omega
        have hnlt : i.val < v.val.length := hbound
        simpa [this] using canonPrefix_succ v.val i.val hnlt
      by_cases hbtrue : b = true
      · simp [hbtrue]
        have hxmem : x ∈ prev.val := hmem.mp hbtrue
        have hxcanon : v.val[i.val]'hbound ∈ canonPrefix v.val i.val := by
          rw [← hprev, ← hx]
          exact hxmem
        rw [hprev, hstep]
        simp [pushNew, hxcanon]
      · simp [hbtrue]
        have hxnot : x ∉ prev.val := by
          intro hm
          exact hbtrue (hmem.mpr hm)
        have hpush : prev.val.length < Usize.max := by
          have hlenv : v.val.length ≤ Usize.max := Slice.length_ineq v
          omega
        step as ⟨r, r_post⟩
        have hxcanon : v.val[i.val]'hbound ∉ canonPrefix v.val i.val := by
          rw [← hprev, ← hx]
          exact hxnot
        rw [r_post, hprev, hstep]
        simp [pushNew, hxcanon, hx]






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



theorem total_fits (v : List U32) (hpre : sumFits v) :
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
    (hpre : sumFits v.val) (hi : i.val ≤ v.val.length)
    (hacc : acc.val = prefixSum v.val i.val) :
    RaveDistinctSum.solution.sum_from v i acc ⦃ r =>
      Int.ofNat r.val = (List.map (fun x => Int.ofNat (UScalar.val x)) v.val).sum ⦄ := by
  generalize hd : v.val.length - i.val = d
  induction d using Nat.strong_induction_on generalizing i acc with
  | h d ih =>
    unfold RaveDistinctSum.solution.sum_from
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



theorem canon_sum_fits (v : List U32) (h : distinct_sum_pre v) : sumFits (canon v) := by
  obtain ⟨_, d, hd, hsum⟩ := h
  have : d = canon v := deduped_eq_canon v d hd
  simpa [sumFits, this] using hsum

theorem distinct_sum.unambiguous :
    ∀ (v : List U32) («o₁» : U64) («o₂» : U64),
      distinct_sum_spec v «o₁» → distinct_sum_spec v «o₂» → o₁ = o₂ := by
  intro v o1 o2 h1 h2
  obtain ⟨_, d1, hd1, hs1⟩ := h1
  obtain ⟨_, d2, hd2, hs2⟩ := h2
  have e1 : d1 = canon v := deduped_eq_canon v d1 hd1
  have e2 : d2 = canon v := deduped_eq_canon v d2 hd2
  apply UScalar.eq_of_val_eq
  have s1 := hs1.2
  have s2 := hs2.2
  rw [e1] at s1
  rw [e2] at s2
  omega

theorem distinct_sum.impl_correct :
    ∀ (v : Aeneas.Std.Slice U32), distinct_sum_pre v.val →
      RaveDistinctSum.spec.distinct_sum v ⦃ r => distinct_sum_spec v.val r ⦄ := by
  intro v hpre
  unfold RaveDistinctSum.spec.distinct_sum RaveDistinctSum.solution.distinct_sum
  have hdedup := dedup_to_correct v (Slice.len v) (by simp [Slice.len_val])
  -- dedup returns canon
  have hlen : (Slice.len v).val = v.val.length := by simp [Slice.len_val]
  apply Aeneas.Std.WP.spec_bind (show RaveDistinctSum.solution.dedup v ⦃ d => d.val = canon v.val ⦄ from by
    unfold RaveDistinctSum.solution.dedup
    apply Aeneas.Std.WP.spec_mono hdedup
    intro d hd
    rw [hd, hlen]
    rfl)
  intro d hd
  simp [alloc.vec.Vec.deref]
  have hslice : (alloc.vec.Vec.deref d).val = canon v.val := by
    simp [alloc.vec.Vec.deref, hd]
  have hfit : sumFits (alloc.vec.Vec.deref d).val := by
    rw [hslice]
    exact canon_sum_fits v.val hpre
  have h0 : (0#u64).val = prefixSum (alloc.vec.Vec.deref d).val 0 := by simp [prefixSum]
  have hr := sum_from_correct (alloc.vec.Vec.deref d) 0#usize 0#u64 hfit (by simp) h0
  apply Aeneas.Std.WP.spec_mono hr
  intro r hsum
  refine ⟨hpre, canon v.val, canon_spec v.val, trivial, ?_⟩
  -- r equals the integer sum of canon
  have : (r.val : ℤ) = ((canon v.val).map (fun x => (x.val : ℤ))).sum := by
    -- hsum is about the deref slice, whose value is canon
    simpa [hslice] using hsum
  simpa using this

end RaveDistinctSum.Proofs
