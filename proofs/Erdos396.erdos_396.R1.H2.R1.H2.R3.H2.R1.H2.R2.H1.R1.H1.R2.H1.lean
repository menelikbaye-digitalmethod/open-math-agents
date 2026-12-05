import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2
import Mathlib
-- Adapted for Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R2.H1 from the merged proof proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R2.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R2
-- Credit: @weed1231
-- Mathlib: Nat.le_sqrt'.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2.H1 := by
  intro p x h
  exact Nat.le_sqrt'.mp h
