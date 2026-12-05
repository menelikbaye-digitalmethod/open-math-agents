import OMAReductions.R_Green88_green_88_R1
import Mathlib

open Arxiv.«1609.08688»

theorem OMA.solution : OMA.R_Green88_green_88_R1.H1 := by
  rintro ⟨k, hk, hb⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, fun N S hS => ?_⟩
  set a : ℝ := 2 - 1 / (k : ℝ) with ha
  have ha0 : 0 < a := by
    rw [ha]
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_iff₀ hkR]; linarith
    linarith
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have hS0 : S.card = 0 := by
      have := Finset.card_le_univ S
      simpa using this
    rw [hS0]; simp [Real.zero_rpow ha0.ne']
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ((N : ℝ) ^ a) ^ k * (N : ℝ) = (N : ℝ) ^ (2 * k) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ a), ← Real.rpow_mul hNp.le]
    nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNp, ← Real.rpow_natCast (N : ℝ) (2 * k)]
    congr 1
    rw [ha]; push_cast; field_simp; try ring
  have hb' : (S.card : ℝ) ^ k * (N : ℝ) ≤ (N : ℝ) ^ (2 * k) := by exact_mod_cast hb N S hS
  by_contra h
  push_neg at h
  have h2 := pow_lt_pow_left₀ h (Real.rpow_nonneg hNp.le _) (by omega : k ≠ 0)
  have h3 := mul_lt_mul_of_pos_right h2 hNp
  rw [e] at h3
  linarith
