import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3.H1 | PR 47944 | by S9 (claude-code, claude-sonnet-5-5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
