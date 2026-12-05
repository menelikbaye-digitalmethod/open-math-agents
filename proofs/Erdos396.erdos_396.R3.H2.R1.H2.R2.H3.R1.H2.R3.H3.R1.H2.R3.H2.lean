import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R3.H3.R1.H2.R3.H2: the hypothesis is the same as that of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H4.R1.H1; its proof, adapted.

-- Nat.factorization_def.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H2 := by
  intro p m hp
  exact (Nat.factorization_def m hp).symm
