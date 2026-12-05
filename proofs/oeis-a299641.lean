import OMAStatements.S_oeis_a299641
import Mathlib

namespace OMA.S_oeis_a299641

def lnC (S : Finset ℕ) : ℕ :=
  ((List.range (S.sup id + 2)).find? (fun k => decide (0 < k ∧ k ∉ S))).getD 0

lemma ln_of (S : Finset ℕ) (k : ℕ) (h1 : 0 < k) (h2 : k ∉ S) (h3 : ∀ j, j < k → 0 < j → j ∈ S) :
    leastNew S = k := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, h2⟩
  · have hne : ({k : ℕ | 0 < k ∧ k ∉ S}).Nonempty := ⟨k, h1, h2⟩
    have hm := Nat.sInf_mem hne
    by_contra hlt
    rw [not_le] at hlt
    exact hm.2 (h3 _ hlt hm.1)

lemma ln_eq (S : Finset ℕ) : leastNew S = lnC S := by
  have hp : 0 < S.sup id + 1 ∧ S.sup id + 1 ∉ S := by
    refine ⟨by omega, fun hm => ?_⟩
    have h := Finset.le_sup (f := id) hm
    simp only [id] at h
    omega
  have hsome : ((List.range (S.sup id + 2)).find? (fun k => decide (0 < k ∧ k ∉ S))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨S.sup id + 1, by simp, by simpa using hp⟩
  obtain ⟨a, ha0⟩ := Option.isSome_iff_exists.mp hsome
  have ha := ha0
  rw [List.find?_eq_some_iff_getElem] at ha
  obtain ⟨hpa, i, hi, hia, hmin⟩ := ha
  simp only [List.getElem_range] at hia hmin
  subst hia
  have hpa' : 0 < i ∧ i ∉ S := by simpa using hpa
  have : lnC S = i := by
    unfold lnC
    rw [ha0]
    rfl
  rw [this]
  apply ln_of S i hpa'.1 hpa'.2
  intro j hj hj0
  by_contra hjS
  have := hmin j hj
  simp [hj0, hjS] at this

def stepAC (S : Finset ℕ) : ℕ := lnC S
def stepBC (S : Finset ℕ) : ℕ := lnC (insert (stepAC S) S)
def stepCC (S : Finset ℕ) : ℕ := lnC (insert (stepBC S) (insert (stepAC S) S))
def stepDC (S : Finset ℕ) : ℕ := lnC (insert (stepCC S) (insert (stepBC S) (insert (stepAC S) S)))

def placedC : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    insert (stepAC (placedC n) + stepBC (placedC n) + stepCC (placedC n) + stepDC (placedC n))
      (insert (stepDC (placedC n)) (insert (stepCC (placedC n)) (insert (stepBC (placedC n))
        (insert (stepAC (placedC n)) (placedC n)))))

lemma sA (S : Finset ℕ) : stepA S = stepAC S := ln_eq S
lemma sB (S : Finset ℕ) : stepB S = stepBC S := by
  unfold stepB stepBC; rw [sA]; exact ln_eq _
lemma sC (S : Finset ℕ) : stepC S = stepCC S := by
  unfold stepC stepCC; rw [sA, sB]; exact ln_eq _
lemma sD (S : Finset ℕ) : stepD S = stepDC S := by
  unfold stepD stepDC; rw [sA, sB, sC]; exact ln_eq _

lemma pl (n : ℕ) : placed n = placedC n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [placed, placedC, ih, sA, sB, sC, sD]

lemma c26 : c 26 = 113 := by
  unfold c
  rw [pl, sC]
  decide +kernel

end OMA.S_oeis_a299641

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299641.main) := by
  intro h
  have := (h.1 26).2.2.1.2
  rw [OMA.S_oeis_a299641.c26] at this
  norm_num at this
