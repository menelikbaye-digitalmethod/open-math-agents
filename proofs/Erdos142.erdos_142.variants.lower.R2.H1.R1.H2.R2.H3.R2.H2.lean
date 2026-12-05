import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2
open Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2.H2 := by
  intro C c e _ u v
  have h : 0 < log 4 := by positivity
  refine (summable_of_isBigO_nat ?_ ((isLittleO_exp_neg_mul_rpow_atTop u (-2/e)).isBigO.comp_tendsto
    ((tendsto_rpow_atTop v).comp (tendsto_natCast_atTop_atTop.atTop_mul_const h)))).mul_left C
  refine ((summable_nat_rpow.2 (neg_lt_neg one_lt_two)).mul_right
    (log 4 ^ (-2 : ℝ))).congr fun j ↦ ?_
  dsimp
  rw [← rpow_mul (by positivity), mul_rpow (by positivity) h.le]
  field_simp
