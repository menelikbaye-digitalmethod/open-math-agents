import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R3
-- Credit: @cristianuibar
-- If a prime does not divide m, its p-adic valuation is zero (Mathlib: padicValNat.eq_zero_of_not_dvd).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3.H3 := by
  intro p m _ hp
  exact padicValNat.eq_zero_of_not_dvd hp
