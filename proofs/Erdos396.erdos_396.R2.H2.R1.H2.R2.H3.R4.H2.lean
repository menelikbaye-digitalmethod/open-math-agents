import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4.H2 := by
  intro p m i hp hi hpm hlt hband
  let q := m / p
  have hmul : p * q = m := Nat.mul_div_cancel' hpm
  have hqp : q < p := by
    by_contra! hle
    have hsq : p ^ 2 ≤ p * q := by
      rw [sq]
      exact Nat.mul_le_mul_left p hle
    omega
  have h2q : p ≤ 2 * q := by
    have hmul2 : p * (p + 1) ≤ p * (2 * q) := by
      calc p * (p + 1)
          ≤ 2 * m := hband
        _ = 2 * (p * q) := by rw [hmul]
        _ = p * (2 * q) := by ring
    have hp1 : p + 1 ≤ 2 * q := Nat.le_of_mul_le_mul_left hmul2 hp.pos
    omega
  refine ⟨1, ?_⟩
  have hdiv : (m + i) / p = q := by
    rw [← hmul, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  rw [pow_one, hdiv, Nat.mod_eq_of_lt hqp]
  exact h2q
