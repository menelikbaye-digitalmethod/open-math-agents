import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2
import Mathlib.Data.Nat.Factorization.Defs

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R2.H2.R2
-- Credit: @tristan-hull
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  refine ⟨?_, hodd⟩
  rw [add_comm, Nat.factorization_eq_zero_iff]
  refine Or.inr (Or.inl ?_)
  rw [← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr hodd

