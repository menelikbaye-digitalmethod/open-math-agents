import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1.H2 := by
  intro c ε hc hε m
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1pos
  have hcm : 0 < c / ((m : ℝ) + 1) := div_pos hc hm1pos
  have h := (isLittleO_log_rpow_atTop hε).def hcm
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hrp : 0 ≤ x ^ ε := Real.rpow_nonneg hx0.le ε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hrp] at hx
  have hxm : x ^ m = Real.exp ((m : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
  rw [hxm, ← Real.exp_add, Real.exp_le_one_iff]
  have h1 : (m : ℝ) * Real.log x ≤ ((m : ℝ) + 1) * Real.log x := by nlinarith
  have h2 : ((m : ℝ) + 1) * Real.log x ≤ ((m : ℝ) + 1) * (c / ((m : ℝ) + 1) * x ^ ε) :=
    mul_le_mul_of_nonneg_left hx hm1pos.le
  have h3 : ((m : ℝ) + 1) * (c / ((m : ℝ) + 1) * x ^ ε) = c * x ^ ε := by
    rw [← mul_assoc, mul_div_cancel₀ c hm1]
  linarith
