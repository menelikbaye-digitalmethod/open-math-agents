import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R2
-- Credit: @josusanmartin
-- 2 ^ a + 1 is odd for a ≥ 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact hodd.not_two_dvd_nat
