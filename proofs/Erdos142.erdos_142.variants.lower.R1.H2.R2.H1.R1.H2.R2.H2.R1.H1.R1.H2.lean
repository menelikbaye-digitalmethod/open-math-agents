import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Eventually log p ≥ 1

Step H2 of reduction R1.H2.R2.H1.R1.H2.R2.H2.R1.H1.R1 of Erdős 142 (reduction by
@JordiPosthumus): for all sufficiently large natural numbers p, 1 ≤ log p.

Proof. For p ≥ 3 we have exp 1 < 2.72 < 3 ≤ p (Mathlib's `Real.exp_one_lt_d9`), which is
1 ≤ log p by `Real.le_log_iff_exp_le`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 3] with p hp
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [Real.exp_one_lt_d9]
