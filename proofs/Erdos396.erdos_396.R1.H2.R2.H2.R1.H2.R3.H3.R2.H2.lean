import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2.H2 :=
  fun n p j _ _ h => h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
