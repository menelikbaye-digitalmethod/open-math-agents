import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2
-- Credit: @tristan-hull
-- H2 := ∀ a b : ℕ, a * b = b * a

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 := by
  intro a b
  exact Nat.mul_comm a b

