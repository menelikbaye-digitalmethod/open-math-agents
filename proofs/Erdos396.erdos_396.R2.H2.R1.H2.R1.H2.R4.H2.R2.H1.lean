import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R2.H1` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H1 := by

  intro p n i j hp hip hin hpdvd _ hcarry_q
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
  have hn_eq : n = p * q + i := by omega
  have hdiv_q : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
  have hn_split : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
    calc n = p * q + i := hn_eq
      _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [← hdiv_q]
      _ = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by rw [pow_succ']; ring
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    have hqlt : q % p ^ j < p ^ j := Nat.mod_lt q (pow_pos hp.pos j)
    have h1 : p * (q % p ^ j) + p ≤ p * p ^ j := by
      calc p * (q % p ^ j) + p = p * (q % p ^ j + 1) := by ring
        _ ≤ p * p ^ j := Nat.mul_le_mul_left p hqlt
    rw [pow_succ']; omega
  have hmod_n : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
    rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod_n]
  calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
    _ ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry_q
    _ = 2 * (p * (q % p ^ j)) := by ring
    _ ≤ 2 * (p * (q % p ^ j) + i) := by omega

