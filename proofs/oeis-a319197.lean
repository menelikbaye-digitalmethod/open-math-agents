import OMAStatements.S_oeis_a319197
theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := by
  intro n m h
  induction n, h using Nat.le_induction with
  | base => exact Nat.fib_dvd 6 _ (dvd_mul_right 6 m)
  | succ n h ih =>
    rw [show 2 ^ (n + 1 - 2) * 3 * m = 2 * (2 ^ (n - 2) * 3 * m) by
      rw [show n + 1 - 2 = n - 2 + 1 by omega]; ring, Nat.fib_two_mul, pow_succ]
    exact mul_dvd_mul ih (Nat.dvd_sub (dvd_mul_right ..) ((dvd_pow_self 2 (by omega)).trans ih))
