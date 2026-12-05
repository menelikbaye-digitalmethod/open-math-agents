import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1
-- Credit: @weed1231
-- 2 n = p ^ j * (2 (n / p ^ j)) + 2 (n % p ^ j) with 2 (n % p ^ j) ≥ p ^ j, so
-- (2 (n / p ^ j) + 1) * p ^ j ≤ 2 n.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H1 := by
  intro n p j hp hc
  have hq : 0 < p ^ j := pow_pos hp j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hmul : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by nlinarith
  have hdiv := (Nat.le_div_iff_mul_le hq).mpr hmul
  omega
