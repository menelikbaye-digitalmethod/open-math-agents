import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1
-- Credit: @weed1231
-- t = p * (t / p), so p ^ 2 = p * p ≤ p * (2 * (t / p)) = 2 * t.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro t p hd hc
  have ht : p * (t / p) = t := Nat.mul_div_cancel' hd
  calc p ^ 2 = p * p := pow_two p
    _ ≤ p * (2 * (t / p)) := Nat.mul_le_mul_left p hc
    _ = 2 * (p * (t / p)) := by ring
    _ = 2 * t := by rw [ht]
