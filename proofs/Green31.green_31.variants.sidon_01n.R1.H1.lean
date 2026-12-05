import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green31_green_31_variants_sidon_01n_R1.H1 := by
  rintro ⟨S, hS, hev⟩
  refine ⟨S, hS, ?_⟩
  filter_upwards [hev] with n hn
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have e : (((2 : ℝ) ^ n) ^ (0.51 : ℝ)) ^ 100 = (2 : ℝ) ^ (51 * n) := by
    rw [← Real.rpow_natCast (((2 : ℝ) ^ n) ^ (0.51 : ℝ)), ← Real.rpow_mul h2n.le]
    rw [show (0.51 : ℝ) * ((100 : ℕ) : ℝ) = ((51 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← pow_mul, mul_comm]
  have hn' : (2 : ℝ) ^ (51 * n) ≤ ((S n).card : ℝ) ^ 100 := by exact_mod_cast hn
  by_contra h
  push_neg at h
  have h3 := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num : (100 : ℕ) ≠ 0)
  rw [e] at h3
  linarith
