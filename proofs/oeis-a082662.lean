import OMAStatements.S_oeis_a082662

-- Problem: A082662 core. s^2 < 2 (2^m s) iff s < 2^(m+1) (s > 0), and the divisors of 2^m sum to
-- 2^(m+1) - 1, so the right side is s <= 2^(m+1) - 1.

theorem OMA.solution : type_of% @OMA.S_oeis_a082662.main := by
  intro m s _ hs
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]
  rw [sq, pow_succ (2 : ℕ) m, ← mul_assoc, mul_comm 2 (2 ^ m),
    Nat.mul_lt_mul_right hs, show (2 : ℕ) - 1 = 1 by decide, Nat.div_one]
  omega
