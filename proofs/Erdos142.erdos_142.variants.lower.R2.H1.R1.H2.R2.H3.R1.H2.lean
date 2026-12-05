import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1

/-! Compare at the natural scale j * log 2, so the logarithm is the same on both sides. -/

open Filter Real
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by
  intro c η hc hη
  have hbase : 0 < log 2 := by positivity
  have scale := tendsto_natCast_atTop_atTop.atTop_mul_const hbase
  have logs := tendsto_log_atTop.comp scale
  have powers := (tendsto_rpow_atTop hη).comp logs
  have series : Summable (fun j : ℕ => ((j : ℝ) * log 2) ^ (-2 : ℝ)) := by
    simpa only [mul_rpow (Nat.cast_nonneg _) hbase.le] using
      (summable_nat_rpow.2 (by norm_num)).mul_right (log 2 ^ (-2 : ℝ))
  apply series.of_norm_bounded_eventually_nat
  filter_upwards [scale.eventually_gt_atTop 0, logs.eventually_gt_atTop 0,
    powers.eventually_ge_atTop (2 / c)] with j hj hl hp
  dsimp at hl hp
  rw [norm_of_nonneg (exp_pos _).le, log_pow, rpow_def_of_pos hj, exp_le_exp,
    rpow_add hl, rpow_one]
  nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).1 hp) hl.le]
