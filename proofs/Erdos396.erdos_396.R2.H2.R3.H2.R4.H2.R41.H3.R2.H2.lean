import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R2.H2`

When `p ∣ n - i`, `i < p`, and `i ≤ n`, writing `q = (n - i) / p` gives `n = p * q + i`,
hence `n / p = q` and `n / p ^ (s + 1) = (n / p) / p ^ s = q / p ^ s`. Taking remainders
modulo `p` yields `(((n - i) / p) / p ^ s) % p = (n / p ^ (s + 1)) % p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2.H2 := by
  intro p n i s hp hip hin hpdvd
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
  have hn_eq : n = p * q + i := by omega
  have hdiv_p : n / p = q := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hip, add_zero]
  have hdiv_pow : n / p ^ (s + 1) = q / p ^ s := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
  rw [hdiv_pow]

