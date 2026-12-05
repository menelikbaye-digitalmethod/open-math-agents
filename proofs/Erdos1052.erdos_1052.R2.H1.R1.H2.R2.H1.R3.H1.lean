import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3.H1 :=
  fun _ _ => Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
