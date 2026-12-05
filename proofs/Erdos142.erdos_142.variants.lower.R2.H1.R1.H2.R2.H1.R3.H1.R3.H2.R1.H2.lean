import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
import Mathlib

/-! Shorter proof of @futurum-dev's cubic threshold comparison.
The singleton witness uses cardinal monotonicity directly, avoiding a general
equivalence between progression freeness and explicit progression formulas. -/

open Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H2 := by
  intro K N A hN _ _ hle hge
  have hr : 1 ≤ r 3 N := by
    apply le_csSup (show BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree 3)} from ?_) ?_
    · refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · refine ⟨{1}, by simpa using (show 1 ≤ N by omega), ?_, by simp⟩
      intro T hT hAP
      rw [← hAP.card]
      exact (Set.encard_mono hT).trans_eq (by simp)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) * (r 3 N : ℝ)^2 := by positivity
  have hc : (A.card : ℝ)^3 ≤ (K : ℝ) * N * (r 3 N : ℝ)^2 := by exact_mod_cast hle
  have hpow : (((r 3 N : ℝ) / N) ^ (2 / 3 : ℝ)) ^ 3 = ((r 3 N : ℝ) / N)^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, hpow] at hge
  have he : (((K : ℝ)+1)*N)^3*((r 3 N : ℝ)/N)^2 =
      ((K : ℝ)+1)^3*((N : ℝ)*(r 3 N : ℝ)^2) := by field_simp
  rw [he] at hge
  have hk : (K : ℝ) < ((K : ℝ)+1)^3 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) K) 3]
  nlinarith [mul_lt_mul_of_pos_right hk hp]
