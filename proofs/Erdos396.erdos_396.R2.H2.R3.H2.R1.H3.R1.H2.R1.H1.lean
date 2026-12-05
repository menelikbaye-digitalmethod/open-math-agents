import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H1 := fun p r i j h => by
  rw [pow_succ']; constructor <;> intro k <;> by_contra! c <;> nlinarith
