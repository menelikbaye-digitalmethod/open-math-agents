import OMAStatements.S_oeis_a122047

open PowerSeries OMA.S_oeis_a122047

theorem shift (n : ℕ) : 2 * (a (n + 5) - a n) = (n + 4) * (n + 4 + 1 : ℤ) := by
  obtain ⟨T, hT⟩ := Int.even_mul_succ_self (n + 4 : ℤ)
  have : ((n:ℤ) + 5) ^ 3 + 6 * (n + 5) ^ 2 + 5 * (n + 5) = n^3+6*n^2+5*n + 30*T := by grind
  simp [a]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a122047.main := by
  refine (and_iff_left_of_imp fun h => ?_).2 fun n hn => ?_
  · ext n
    rcases n with _|_|_|_|_|_|_|_|n <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, h] <;> first | ring1 | norm_num [a]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := shift (m + 1); have := shift (m + 2); have := shift (m + 3)
  push_cast at *
  linarith [shift m]
