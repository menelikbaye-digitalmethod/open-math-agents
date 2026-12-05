import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H2 := by
  intro p m i hp h2i hpm hlt hband
  let q := m / p
  have hmul : p * q = m := Nat.mul_div_cancel' hpm
  have hqp : q < p := by
    by_contra! hle
    have hsq : p ^ 2 ≤ p * q := by
      rw [sq]
      exact Nat.mul_le_mul_left p hle
    omega
  have hlt2 : m + i < p ^ 2 := by
    have h1 : q + 1 ≤ p := hqp
    have h2 : p * (q + 1) ≤ p * p := Nat.mul_le_mul_left p h1
    rw [← sq] at h2
    nlinarith
  refine ⟨2, le_rfl, ?_⟩
  rw [Nat.mod_eq_of_lt hlt2]
  have hsq_le : p ^ 2 ≤ p * (p + 1) := by nlinarith
  omega
