import OMAReductions.R_oeis_a237721_R1_H1_R1
import Mathlib
-- Credit: @josephabickel
open Real

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1.H1 := by
  intro hsq z hz
  have h := hsq z hz
  have hz1 : (1 : ℝ) < z := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 73.2) hz
  have hz0 : 0 < z := lt_trans (by norm_num) hz1
  have hlog : 0 < log z := log_pos hz1
  have hπ : 0 < π := pi_pos
  have hden : 0 < 64 * π ^ 2 := by positivity
  have hsq' : |Chebyshev.psi z - z| ^ 2 < (z * (log z) ^ 4) / (64 * π ^ 2) := by
    rw [sq_abs]
    have : (Chebyshev.psi z - z) ^ 2 * (64 * π ^ 2) < z * (log z) ^ 4 := by
      rw [mul_comm]; exact h
    exact (lt_div_iff₀ hden).mpr this
  have hrt : |Chebyshev.psi z - z| < sqrt ((z * (log z) ^ 4) / (64 * π ^ 2)) := by
    have hb : 0 < (z * (log z) ^ 4) / (64 * π ^ 2) := by positivity
    have ha : 0 ≤ |Chebyshev.psi z - z| := abs_nonneg _
    have : |Chebyshev.psi z - z| ^ 2 < (sqrt ((z * (log z) ^ 4) / (64 * π ^ 2))) ^ 2 := by
      rwa [sq_sqrt (le_of_lt hb)]
    exact (sq_lt_sq₀ ha (sqrt_nonneg _)).mp this
  have hform : sqrt ((z * (log z) ^ 4) / (64 * π ^ 2)) =
      sqrt z * (log z) ^ 2 / (8 * π) := by
    have hz' : 0 ≤ z := le_of_lt hz0
    have hlog0 : 0 ≤ log z := le_of_lt hlog
    have hπ0 : 0 ≤ π := le_of_lt hπ
    have hlog4 : log z ^ 4 = (log z ^ 2) ^ 2 := by ring
    have h64 : sqrt (64 : ℝ) = 8 := by norm_num
    have hπsq : sqrt (π ^ 2) = π := sqrt_sq hπ0
    have hlogsq : sqrt (log z ^ 4) = log z ^ 2 := by
      rw [hlog4, sqrt_sq (sq_nonneg _)]
    calc
      sqrt ((z * log z ^ 4) / (64 * π ^ 2))
        = sqrt (z * log z ^ 4) / sqrt (64 * π ^ 2) := sqrt_div (by positivity) _
      _ = sqrt z * sqrt (log z ^ 4) / (sqrt (64 : ℝ) * sqrt (π ^ 2)) := by
          rw [sqrt_mul hz', sqrt_mul (by positivity : (0 : ℝ) ≤ 64)]
      _ = sqrt z * (log z) ^ 2 / (8 * π) := by
          rw [hlogsq, h64, hπsq]
  rwa [hform] at hrt
