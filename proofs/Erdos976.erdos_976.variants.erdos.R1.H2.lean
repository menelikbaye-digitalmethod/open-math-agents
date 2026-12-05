import OMAReductions.R_Erdos976_erdos_976_variants_erdos_R1

open Real Filter

theorem OMA.solution : OMA.R_Erdos976_erdos_976_variants_erdos_R1.H2 := by
  intro c hc
  have t := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [t.eventually_gt_atTop 0, (tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp t).eventually ((isLittleO_pow_exp_pos_mul_atTop 2 hc).bound one_pos)]
    with n h1 h2 h3
  simp only [Function.comp, norm_pow, norm_eq_abs, sq_abs, one_mul, abs_exp] at h1 h2 h3 ⊢
  rw [abs_mul, abs_mul, rpow_def_of_pos h1, rpow_def_of_pos h1, abs_exp, abs_exp]
  rw [mul_comm c] at h3
  gcongr
  nlinarith [log_le_self (by linarith : 0 ≤ log (log n)), log_nonneg h2]
