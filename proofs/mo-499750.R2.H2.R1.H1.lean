import OMAReductions.R_mo_499750_R2_H2_R1
import Mathlib

/-!
# mo-499750.R2.H2.R1.H1: x / (log x - 11/10) is monotone on [32, ∞)

With log (b/a) ≤ b/a - 1: b (log a - 1.1) - a (log b - 1.1) ≥ (b - a)(log a - 2.1) ≥ 0, since
log a ≥ log 32 = 5 log 2 > 2.1.
-/

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have L1 := Real.log_two_gt_d9
  have hla : 3.4 ≤ Real.log a := by
    have := Real.log_le_log (by norm_num) ha
    linarith
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hdiv : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (ne_of_gt hb0) (ne_of_gt ha0)] at hdiv
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have h1 := mul_le_mul_of_nonneg_left hdiv ha0.le
    have h2 : a * (b / a - 1) = b - a := by field_simp
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
