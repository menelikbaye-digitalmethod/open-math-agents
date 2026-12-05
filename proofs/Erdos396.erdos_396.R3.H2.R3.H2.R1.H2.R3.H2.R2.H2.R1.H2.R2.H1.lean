import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H2.R2
-- Credit: @weed1231
-- If v < v_p(m) then p ^ (v + 1) divides p ^ v_p(m), which divides m.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro p m v _ hnd
  by_contra h
  exact hnd ((pow_dvd_pow p (Nat.succ_le_of_lt (not_le.mp h))).trans pow_padicValNat_dvd)
