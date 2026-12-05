import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3

-- Credit: @DPS0340 (Euler product adapted from reductions/Erdos1052.erdos_1052.R1.lean, @adammcarter)
-- The proof below specializes the arithmetic argument to this step.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3.H1 := by
  intro p e
  simp [Nat.Coprime]
