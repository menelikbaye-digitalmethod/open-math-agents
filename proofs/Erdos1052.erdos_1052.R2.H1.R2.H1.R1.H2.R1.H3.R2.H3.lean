import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R2
-- Credit: @Stewasev
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    have h2 : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact h2.add_one
  refine ⟨?_, hodd⟩
  rw [add_comm]
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr hodd

