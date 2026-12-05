import OMAStatements.S_oeis_a002815

open PowerSeries OMA.S_oeis_a002815 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002815.main := by
  have step (n : ℕ) : a (n + 1) = a n + 1 + (n + 1).primeCounting := by
    unfold a
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    ac_rfl
  have primes (n : ℕ) : (n + 1).primeCounting =
      n.primeCounting + (if (n + 1).Prime then 1 else 0) :=
    Nat.count_succ Nat.Prime (n + 1)
  rw [pow_two, ← mul_assoc]
  ext1 n
  rcases n with _ | _ | n <;>
    simp only [mul_sub, mul_one, map_sub, coeff_zero_mul_X, coeff_succ_mul_X, coeff_mk]
  · simp [a, Nat.not_prime_zero]
  · simp [a, Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
      Nat.not_prime_zero, Nat.not_prime_one]
  · simp (disch := omega) [step, primes]
    split <;> omega
