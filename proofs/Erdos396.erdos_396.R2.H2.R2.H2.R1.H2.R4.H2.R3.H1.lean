import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R3.H1` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro p n i d hp hip hin hpdvd
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
  have hn_eq : n = p * q + i := by omega
  have hdiv_p : n / p = q := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hip, add_zero]
  have hdiv_pow : n / p ^ (d + 1) = q / p ^ d := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
  rw [hdiv_pow]
