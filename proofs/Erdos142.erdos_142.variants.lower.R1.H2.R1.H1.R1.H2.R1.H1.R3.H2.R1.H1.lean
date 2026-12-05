import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1: exact natural ceiling threshold.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro n x
  exact Nat.ceil_le.symm
