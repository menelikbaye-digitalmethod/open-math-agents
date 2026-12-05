import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R2.H1`

If `p ≤ 2 * ((n / p ^ r) % p)`, then `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))` by base-`p`
extraction `(n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r`, which forces a Legendre quotient
jump `2 * (n / p ^ (r + 1)) < (2 * n) / p ^ (r + 1)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2.H1 := by
  intro p n r hp _ hdig
  have hq_pos : 0 < p ^ (r + 1) := pow_pos hp.pos (r + 1)
  have hrem : (n / p ^ r) % p * p ^ r ≤ n % p ^ (r + 1) := by
    have h1 : (n / p ^ r) % p = (n % (p ^ r * p)) / p ^ r := by
      rw [Nat.mod_mul_right_div_self]
    rw [pow_succ, h1]
    exact Nat.div_mul_le_self (n % (p ^ r * p)) (p ^ r)
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ, mul_comm]
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
      _ = 2 * ((n / p ^ r) % p * p ^ r) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hrem
  have hdm := Nat.div_add_mod n (p ^ (r + 1))
  have h1 : (2 * (n / p ^ (r + 1)) + 1) * p ^ (r + 1) ≤ 2 * n := by
    have e : (2 * (n / p ^ (r + 1)) + 1) * p ^ (r + 1) =
        2 * (p ^ (r + 1) * (n / p ^ (r + 1))) + p ^ (r + 1) := by ring
    rw [e]
    omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq_pos).mpr h1)

