import OMAStatements.S_oeis_a059304

open Polynomial Finset in
-- The double sum is the coefficient of X^n in ((1 + X) + 1)^n * ((1 + X) + 1)^n = (X + 2)^(2n).
theorem OMA.solution : type_of% @OMA.S_oeis_a059304.main := fun n => by
  have h := coeff_X_add_C_pow 2 (n + n) n
  rw [pow_add, show (X + C 2 : ℕ[X]) = 1 + X + 1 by simp; ring, add_pow, sum_mul_sum] at h
  simp [coeff_one_add_X_pow, mul_mul_mul_comm _ _ (_ ^ _), ← pow_add, ← Nat.cast_mul] at h
  rw [OMA.S_oeis_a059304.a, two_mul, sq, Nat.mul_div_assoc _ (n.factorial_mul_factorial_dvd_factorial_add n), ← Nat.add_choose, ← h]
  simp [mul_comm]
