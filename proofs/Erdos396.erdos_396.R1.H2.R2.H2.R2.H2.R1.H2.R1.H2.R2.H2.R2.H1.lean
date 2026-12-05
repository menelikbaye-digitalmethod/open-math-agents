import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2
-- Credit: @weed1231
-- Mathlib: Nat.factorization_prime_le_iff_dvd.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro a b ha hb h
  exact (Nat.factorization_prime_le_iff_dvd ha.ne' hb.ne').mp h
