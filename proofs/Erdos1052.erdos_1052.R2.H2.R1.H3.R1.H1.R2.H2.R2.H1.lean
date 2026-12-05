import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R2.H1 := by
  intro p e
  exact (Nat.coprime_add_self_left (m := 1) (n := p ^ e)).mpr (Nat.coprime_one_left _)
