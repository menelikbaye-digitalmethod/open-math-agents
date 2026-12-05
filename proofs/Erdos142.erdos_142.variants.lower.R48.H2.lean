import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48

-- `N / log N` divided by `N / (log N) ^ (1 + ε)` is `(log N) ^ ε`, which tends to infinity.
open Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48.H2 := fun ε h => by
  have l := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine .of_tendsto_div_atTop (((tendsto_rpow_atTop h).comp l).congr' ?_)
  filter_upwards [l.eventually_gt_atTop 0, eventually_gt_atTop 0] with N (a : 0 < Real.log N) b
  simp [Real.rpow_add a]
  field_simp
