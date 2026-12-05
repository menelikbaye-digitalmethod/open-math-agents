import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro d F hF h4 hd
  exact ⟨hF.ne_zero, by omega, by omega⟩
