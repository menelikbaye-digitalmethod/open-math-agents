import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R1
-- Credit: @futurum-dev

/-! The reduction file itself proves this statement as `val_bound` (by the reduction's author, @PetrouilFan). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1.H2 :=
  OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1.val_bound
