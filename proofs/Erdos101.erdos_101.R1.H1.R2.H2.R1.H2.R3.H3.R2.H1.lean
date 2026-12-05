import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have hD : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  rw [Finset.card_union_of_disjoint hD, Finset.card_union_of_disjoint h12]
