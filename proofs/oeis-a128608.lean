import OMAStatements.S_oeis_a128608

open ArithmeticFunction OMA.S_oeis_a128608

-- 751530^3 is a term (its sigma is 1292054400^2) whose exponent gcd is divisible by 3, not 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128608.main) := fun h => by
  have e := h.1 (751530 ^ 3) ⟨by norm_num, ⟨751530, 3, by norm_num, by norm_num, rfl⟩, 1292054400, 2, by norm_num, by norm_num, by
    rw [show (751530 : ℕ) ^ 3 = 2 ^ 3 * (3 ^ 3 * (5 ^ 3 * (13 ^ 3 * (41 ^ 3 * 47 ^ 3)))) by norm_num]
    simp (disch := norm_num) only [isMultiplicative_sigma.map_mul_of_coprime, sigma_one_apply_prime_pow, Finset.sum_range_succ]
    norm_num⟩ (by norm_num) (by norm_num)
  have : 3 ∣ egcd (751530 ^ 3) := Finset.dvd_gcd fun p _ => by rw [Nat.factorization_pow]; simp
  omega

