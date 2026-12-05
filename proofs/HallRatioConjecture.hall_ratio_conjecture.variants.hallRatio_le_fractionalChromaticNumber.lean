import FormalConjectures.Paper.HallRatioConjecture

-- Original proof: @LordMike, PR #489; prior shortening: @kanato1ili, PR #23648.
/-! Bound the Hall ratio by counting weighted vertex–independent-set incidences. -/
open Finset SimpleGraph

theorem OMA.solution : type_of% @HallRatioConjecture.hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber := by
  intro V _ _ G
  classical
  unfold HallRatioConjecture.hallRatio
  apply Real.sSup_le _ G.fractionalChromaticNumber_nonneg
  rintro r ⟨S, hS, rfl⟩
  apply le_csInf G.fractionalColoringWeights_nonempty
  rintro t ⟨w, hw, rfl⟩
  apply div_le_of_le_mul₀ (by positivity) (sum_nonneg fun I _ => hw.nonneg I)
  calc
    (S.card : ℝ) = ∑ v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S, ∑ I ∈ (univ : Finset (Finset V)).filter (fun I => v ∈ I), w I :=
      sum_le_sum fun v _ => hw.cover v
    _ = ∑ I, w I * ((I.filter (fun v => v ∈ S)).card : ℝ) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [filter_mem_eq_inter, inter_comm, mul_comm]
    _ ≤ ∑ I, w I * ((G.induce (S : Set V)).indepNum : ℝ) := by
      apply sum_le_sum
      intro I _
      by_cases h : w I = 0
      · simp [h]
      apply mul_le_mul_of_nonneg_left _ (hw.nonneg I)
      norm_cast
      rw [← card_subtype]
      apply IsIndepSet.card_le_indepNum
      intro x hx y hy hxy
      exact hw.indep I h (by simpa using hx) (by simpa using hy)
        (Subtype.val_injective.ne hxy)
    _ = (∑ I, w I) * ((G.induce (S : Set V)).indepNum : ℝ) := (sum_mul ..).symm
