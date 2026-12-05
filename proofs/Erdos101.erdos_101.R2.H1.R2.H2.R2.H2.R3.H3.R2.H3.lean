import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
