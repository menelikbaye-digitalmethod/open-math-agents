import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R2.H1
-- Credit: @dogaozden

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
