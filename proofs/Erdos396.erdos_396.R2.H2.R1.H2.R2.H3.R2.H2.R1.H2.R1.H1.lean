import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1
-- Credit: @weed1231
-- n / p / p = n / (p * p) = n / p ^ 2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p
  rw [Nat.div_div_eq_div_mul, pow_two]
