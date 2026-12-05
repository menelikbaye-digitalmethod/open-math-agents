import OMAStatements.S_oeis_a140955
import Mathlib

namespace OMA.S_oeis_a140955

theorem reps_le (n : ℕ) : twoPrimeReps n ≤ distinctReps n + 1 := by
  let A := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧ p ≤ n-p)
  let B := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧ p < n-p)
  have hsub : A ⊆ B ∪ {n/2} := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_range] at hp
    simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    rcases hp with ⟨hr,hp,hq,hle⟩
    by_cases hlt : p < n-p
    · exact Or.inl ⟨hr,hp,hq,hlt⟩
    · right; omega
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le B ({n/2} : Finset ℕ)
  simp only [Finset.card_singleton] at hu
  change A.card ≤ B.card + 1
  omega

theorem finite_check : ∀ n ∈ Finset.range 129, inSeq n → n ≤ 38 := by
  unfold inSeq distinctReps
  decide +kernel

theorem solution (h : A056636 3 = 128) : inSeq 38 ∧ ∀ n : ℕ, inSeq n → n ≤ 38 := by
  have hb : BddAbove {n : ℕ | Even n ∧ twoPrimeReps n ≤ 3} := by
    by_contra hn
    have := Nat.sSup_of_not_bddAbove hn
    unfold A056636 at h
    omega
  constructor
  · unfold inSeq distinctReps
    decide +kernel
  · intro n hn
    have hnset : n ∈ {n : ℕ | Even n ∧ twoPrimeReps n ≤ 3} := by
      refine ⟨hn.1, ?_⟩
      have hr := reps_le n
      have hd : distinctReps n < 2 := hn.2
      omega
    have hbound : n ≤ 128 := by
      have hs := le_csSup hb hnset
      change n ≤ A056636 3 at hs
      omega
    exact finite_check n (Finset.mem_range.mpr (by omega)) hn

end OMA.S_oeis_a140955

theorem OMA.solution : type_of% @OMA.S_oeis_a140955.main :=
  OMA.S_oeis_a140955.solution