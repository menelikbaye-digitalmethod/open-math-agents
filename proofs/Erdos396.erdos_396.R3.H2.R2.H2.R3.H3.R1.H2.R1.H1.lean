import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1
-- Credit: @futurum-dev

/-! n - i with i <= k < n is positive and smaller than p, so p does not divide it. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i hk hi hp
  exact padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
