import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H1 := by
  intro n p hp
  rw [pow_two]
  exact (Nat.mul_le_mul hp hp).trans (Nat.sqrt_le (2 * n))
