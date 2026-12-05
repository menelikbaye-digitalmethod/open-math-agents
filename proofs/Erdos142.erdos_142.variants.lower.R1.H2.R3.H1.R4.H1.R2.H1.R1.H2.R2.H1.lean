import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H1.R1.H2.R2
-- Credit: @Greenwoodyy
-- This is Mathlib's natural-ceiling criterion `Nat.ceil_le`, read right to left.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1_H2_R2.H1 := by
  intro n x
  exact Nat.ceil_le.symm
