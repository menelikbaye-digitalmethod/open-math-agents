import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1
import Mathlib


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1.H2 := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
