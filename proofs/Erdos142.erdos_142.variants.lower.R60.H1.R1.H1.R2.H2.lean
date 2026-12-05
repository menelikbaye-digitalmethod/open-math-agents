import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2

/-! Summability of a quadratically weighted stretched exponential. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2.H2 := by
  intro c ε hc hε
  have hs := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  apply Summable.of_norm_bounded_eventually_nat (hs.mul_left 4)
  have hlog := ((isLittleO_log_rpow_atTop hε).bound (show 0 < c / 4 by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hx : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hp : 0 < (j : ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (Real.rpow_nonneg hp.le ε)] at hj
  have he : exp (-c * (j : ℝ) ^ ε) ≤ ((j : ℝ) ^ 4)⁻¹ := by
    calc
      _ ≤ exp (-(4 * log (j : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, show (4 : ℝ) * log (j : ℝ) = (4 : ℕ) * log (j : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hp]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((j : ℝ) + 1) ^ 2 * ((j : ℝ) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ _ := by
      field_simp [hp.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (j : ℝ) ^ 2 * (3 * j + 1) by positivity)]
