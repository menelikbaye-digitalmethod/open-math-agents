import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2.H2 := by
  rintro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
