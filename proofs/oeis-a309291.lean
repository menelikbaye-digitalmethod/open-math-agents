import OMAStatements.S_oeis_a309291

open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a309291.main := by
  intro k hk
  have : k ^ 2 + k < k ! := by
    induction k, hk using le_induction with
    | base => decide
    | succ => rw [factorial_succ]; nlinarith
  intro q hq _ _
  by_contra h
  have hm := minFac_prime (show (k)! - q ≠ 1 by omega)
  have hl : _ ≤ k := (Nat.pow_le_pow_iff_left two_ne_zero).1 ((minFac_sq_le_self (by omega) h).trans (by omega))
  have := (prime_dvd_prime_iff_eq hm hq).1 ((dvd_sub_iff_right (by omega) (dvd_factorial hm.pos hl)).1 (minFac_dvd _))
  omega
