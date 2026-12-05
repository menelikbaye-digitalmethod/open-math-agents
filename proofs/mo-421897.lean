import OMAStatements.S_mo_421897
import Mathlib

open Finset OMA.S_mo_421897

open Classical in
theorem OMA.count_eq (n k r : ℕ) : coverCount n k r =
    ((((univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter
      (fun S => covers k S)).card : ℤ) := by
  unfold coverCount
  have h1 : ∀ T ∈ (pairs n).powerset,
      (-1:ℤ)^T.card * ((avoiding k T).card.choose r : ℤ) =
      ∑ S ∈ (univ : Finset (Equiv.Perm (Fin n))).powersetCard r,
        if (∀ ab ∈ T, ∀ p ∈ S, k < gap p ab.1 ab.2) then (-1:ℤ)^T.card else 0 := by
    intro T _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [← card_powersetCard]
    congr 2
    ext S
    simp only [mem_powersetCard, mem_filter, subset_iff, avoiding, mem_univ, true_and, implies_true]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨hc, fun ab hab p hp => h hp ab hab⟩
    · rintro ⟨hc, h⟩
      exact ⟨fun p hp ab hab => h ab hab p hp, hc⟩
  rw [sum_congr rfl h1, sum_comm, ← sum_boole]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  have h2 : (pairs n).powerset.filter (fun T => ∀ ab ∈ T, ∀ p ∈ S, k < gap p ab.1 ab.2) =
      ((pairs n).filter (fun ab => ∀ p ∈ S, k < gap p ab.1 ab.2)).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨h, h'⟩ ab hab
      exact ⟨h hab, h' ab hab⟩
    · intro h
      exact ⟨fun ab hab => (h hab).1, fun ab hab => (h hab).2⟩
  rw [h2, sum_powerset_neg_one_pow_card]
  have hiff : (pairs n).filter (fun ab => ∀ p ∈ S, k < gap p ab.1 ab.2) = ∅ ↔ covers k S := by
    rw [filter_eq_empty_iff]
    unfold covers
    constructor
    · intro h ab hab
      by_contra hc
      simp only [not_exists, not_and, not_le] at hc
      exact h hab hc
    · intro h ab hab hc
      obtain ⟨p, hp, hle⟩ := h ab hab
      exact absurd (hc p hp) (not_lt.mpr hle)
  by_cases hcv : covers k S
  · rw [if_pos (hiff.2 hcv), if_pos hcv]
  · rw [if_neg (fun h => hcv (hiff.1 h)), if_neg hcv]

theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  intro n k r
  classical
  rw [OMA.count_eq]
  rw [Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨S, hS⟩
    rw [mem_filter, mem_powersetCard] at hS
    exact ⟨S, hS.1.2, hS.2⟩
  · rintro ⟨S, hc, hcov⟩
    exact ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, hcov⟩⟩
