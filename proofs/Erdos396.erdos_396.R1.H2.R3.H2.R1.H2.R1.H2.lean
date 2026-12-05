import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro n p hp hn
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  apply Finset.Ico_subset_Ico_right
  have hlog : Nat.log p n ≤ n := Nat.log_le_self p n
  omega
