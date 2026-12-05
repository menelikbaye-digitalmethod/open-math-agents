import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R1.H3.R1
-- Credit: @weed1231
-- Mathlib: Nat.Prime.pow_dvd_iff_le_factorization.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1.H1 := by
  intro p m a hp hm hd
  exact (hp.pow_dvd_iff_le_factorization hm.ne').mp hd
