import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H2_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H2_R2.H1 := by
  intro n x
  exact Nat.ceil_le.symm
