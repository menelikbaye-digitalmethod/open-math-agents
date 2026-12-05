import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R2
import Mathlib
open Real
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R2.H3 := by
  intro x hx
  have o : (64 : ℝ) ≤ x := by exact_mod_cast hx
  have p := log_pos (by linarith : (1 : ℝ) < x)
  have e : log 16 = 4 * log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have b := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x + 1) / 16)
  rw [log_div (by positivity) (by norm_num), e] at b
  have g := Chebyshev.pi_ge x
  rw [div_le_iff₀ p] at g ⊢
  nlinarith [log_two_gt_d9,
    mul_le_mul_of_nonneg_right (le_of_lt log_two_gt_d9) (by linarith : (0 : ℝ) ≤ 4 * x - 16)]
