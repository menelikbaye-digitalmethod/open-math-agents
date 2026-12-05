import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
