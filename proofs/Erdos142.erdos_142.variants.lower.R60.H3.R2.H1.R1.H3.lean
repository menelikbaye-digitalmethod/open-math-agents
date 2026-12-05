import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1

/-! Fixed powers of the iterated logarithm are eventually bounded by the logarithm. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1.H3 := by
  intro C
  have hlim : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hiter : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlim
  have hdom := ((isLittleO_pow_exp_atTop (n := C)).const_mul_left
    ((C : ℝ) * 8 ^ C)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hiter.eventually hdom, hiter.eventually_ge_atTop 1,
    hlim.eventually_gt_atTop 0] with N hN hx hy
  let x := log (log (N : ℝ))
  change 1 ≤ x at hx
  change ‖(C : ℝ) * 8 ^ C * x ^ C‖ ≤ 1 * ‖exp x‖ at hN
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (exp_pos _), one_mul, exp_log hy] at hN
  intro r hr hbound
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlog := Real.log_le_log hrpos hbound
  rw [log_mul (by norm_num) (pow_ne_zero _ hy.ne'), log_pow] at hlog
  have hbase : 1 + log (r : ℝ) ≤ 8 * x := by
    change log (r : ℝ) ≤ log 4 + _ * x at hlog
    norm_num at hlog
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  calc
    (C : ℝ) * (1 + log (r : ℝ)) ^ C ≤ C * (8 * x) ^ C := by
      gcongr
    _ = C * 8 ^ C * x ^ C := by rw [mul_pow, mul_assoc]
    _ ≤ _ := hN
