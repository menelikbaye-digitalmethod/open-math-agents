import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2
-- Credit: @tristan-hull
-- H3 := ∀ a : ℕ, 0 ≤ a

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a
  exact Nat.zero_le a

