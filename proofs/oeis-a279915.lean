import OMAStatements.S_oeis_a279915

/-! The counterexample x=127, y=173369889 is due to @agchua (#26182). -/

open ArithmeticFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279915.main) := fun H => by
  have : sigma 1 173369889 = 349491681 := by
    rw [show 173369889 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 ^ 4 * 7 ^ 2 * 11 ^ 2) (19 ^ 2)),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 ^ 4 * 7 ^ 2) (11 ^ 2)),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 ^ 4) (7 ^ 2)),
      sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7),
      sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  obtain ⟨r, hr⟩ := H.1.2 127 173369889 (by norm_num) (by norm_num)
    (by rw [this, Nat.totient_prime (by norm_num : Nat.Prime 127)])
  omega
