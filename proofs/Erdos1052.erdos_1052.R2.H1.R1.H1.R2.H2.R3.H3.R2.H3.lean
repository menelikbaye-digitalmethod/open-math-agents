import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3_H3_R2

-- Copied from the accepted proof of step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H1.R2.H3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3_H3_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, hodd⟩
  rw [add_comm]
  exact hodd.not_two_dvd_nat
