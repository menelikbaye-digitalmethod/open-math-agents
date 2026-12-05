import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R1.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R1.H3.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2.H2 := by
  intro S X Y Z hx hy hz
  exact ⟨Finset.card_le_card hx, Finset.card_le_card hy, Finset.card_le_card hz⟩
