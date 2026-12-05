import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R2

/-! A prime power is coprime to one more than itself. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
