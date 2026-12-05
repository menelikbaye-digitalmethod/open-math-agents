import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1: a power 2 ^ j with j at most 2 is at most 4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1 := by
  rintro _ ⟨j, hj, rfl⟩
  exact Nat.pow_le_pow_right Nat.zero_lt_two hj
