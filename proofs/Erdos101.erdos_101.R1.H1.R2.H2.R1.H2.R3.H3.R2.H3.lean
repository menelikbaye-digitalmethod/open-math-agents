import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 s1 t hh3 ht
  linear_combination hh3 - ht
