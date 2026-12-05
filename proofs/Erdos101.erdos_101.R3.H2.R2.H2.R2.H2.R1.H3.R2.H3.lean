import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 s1 t heq hmul
  calc
    (1 - t) * h3 = h3 - t * h3 := by ring
    _ = h3 - s1 * h2 := by rw [hmul]
    _ = (1 - s1) * h1 + s1 * h2 - s1 * h2 := by rw [heq]
    _ = (1 - s1) * h1 := by ring
