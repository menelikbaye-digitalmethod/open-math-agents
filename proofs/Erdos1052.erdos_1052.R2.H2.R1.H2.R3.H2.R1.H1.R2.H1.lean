import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R2.H1: 1 + x is coprime to x.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R2.H1 :=
  fun _ _ => Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
