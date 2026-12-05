import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R2.H2.R1.H2.R2.H1: exact natural ceiling threshold.
-- Credit: @weed1231
-- Original ceiling proof of weed1231 reused on this distinct parent with credit.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R2.H1 := by
  intro n x
  exact Nat.ceil_le.symm
