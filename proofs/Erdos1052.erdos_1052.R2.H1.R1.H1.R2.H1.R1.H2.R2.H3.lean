import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H2.R2.H3
-- Credit: @dogaozden

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, hodd⟩
  rw [add_comm]
  exact hodd.not_two_dvd_nat
