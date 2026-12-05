import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H1 := fun C T B h s k => by
  have := Finset.card_sdiff_add_card_eq_card s
  have : 4 * B.card < T.card := by nlinarith
  omega
