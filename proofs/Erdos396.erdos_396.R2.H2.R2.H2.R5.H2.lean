import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R5
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R5.H2`

Using `(n / p ^ r) % p = (n % (p ^ r * p)) / p ^ r` (`Nat.mod_mul_right_div_self`) and
`((n % p ^ (r + 1)) / p ^ r) * p ^ r ≤ n % p ^ (r + 1)` (`Nat.div_mul_le_self`), any
upper-half base-`p` digit `p ≤ 2 * ((n / p ^ r) % p)` yields `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H2 := by
  intro p n r _ hdig
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
    _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
    _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
    _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
    _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]

