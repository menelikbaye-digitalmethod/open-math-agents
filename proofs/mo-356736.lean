import OMAStatements.S_mo_356736

/-!
Disproof. The claim fails for N = 2^9 * 5 * 11 * 83 * 89 * 101 * 191831 = 4030332846763520.
* sigma and phi are multiplicative, and the seven factors are pairwise coprime prime powers, so
  sigma(N) = 1023 * 6 * 12 * 84 * 90 * 102 * 191832 = 10895600026967040 and
  phi(N) = 256 * 4 * 10 * 82 * 88 * 100 * 191830 = 1417467166720000.
* Hence sigma(N) = 2 * (N + phi(N)), so N + phi(N) divides sigma(N), while N is positive, N is not 2,
  and N = 6 * 671722141127253 + 2 is not a multiple of 6.
In Lean, N stays a product expression until the last norm_num: each step peels one coprime factor
off with multiplicativity (coprimality and primality by norm_num), and sigma(2^9) is a ten-term
geometric sum.
-/

namespace OMA.S_mo_356736.Pf

open ArithmeticFunction

/-- `σ₁(p) = p + 1` for a prime `p`. -/
theorem mo356736_sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- `σ₁(2^9) = 1 + 2 + ⋯ + 2^9 = 1023`. -/
theorem mo356736_sigma_two_pow : sigma 1 (2 ^ 9) = 1023 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simp [Finset.sum_range_succ]

/-- Multiplicativity of `σ₁` on coprime arguments. -/
theorem mo356736_sigma_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem mo356736_prime_191831 : Nat.Prime 191831 := by norm_num

/-- `σ₁(N)`, factor by factor. -/
theorem mo356736_sigma_N :
    sigma 1 (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831) = 1023 * 6 * 12 * 84 * 90 * 102 * 191832 := by
  calc sigma 1 (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831)
      = sigma 1 (2 ^ 9 * 5 * 11 * 83 * 89 * 101) * sigma 1 191831 :=
        mo356736_sigma_mul (by norm_num)
    _ = sigma 1 (2 ^ 9 * 5 * 11 * 83 * 89) * sigma 1 101 * sigma 1 191831 := by
        rw [mo356736_sigma_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11 * 83 * 89) 101)]
    _ = sigma 1 (2 ^ 9 * 5 * 11 * 83) * sigma 1 89 * sigma 1 101 * sigma 1 191831 := by
        rw [mo356736_sigma_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11 * 83) 89)]
    _ = sigma 1 (2 ^ 9 * 5 * 11) * sigma 1 83 * sigma 1 89 * sigma 1 101 * sigma 1 191831 := by
        rw [mo356736_sigma_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11) 83)]
    _ = sigma 1 (2 ^ 9 * 5) * sigma 1 11 * sigma 1 83 * sigma 1 89 * sigma 1 101 *
          sigma 1 191831 := by
        rw [mo356736_sigma_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5) 11)]
    _ = sigma 1 (2 ^ 9) * sigma 1 5 * sigma 1 11 * sigma 1 83 * sigma 1 89 * sigma 1 101 *
          sigma 1 191831 := by
        rw [mo356736_sigma_mul (by norm_num : Nat.Coprime (2 ^ 9) 5)]
    _ = 1023 * 6 * 12 * 84 * 90 * 102 * 191832 := by
        rw [mo356736_sigma_two_pow, mo356736_sigma_prime (by norm_num : Nat.Prime 5),
          mo356736_sigma_prime (by norm_num : Nat.Prime 11),
          mo356736_sigma_prime (by norm_num : Nat.Prime 83),
          mo356736_sigma_prime (by norm_num : Nat.Prime 89),
          mo356736_sigma_prime (by norm_num : Nat.Prime 101),
          mo356736_sigma_prime mo356736_prime_191831]

/-- `φ(N)`, factor by factor. -/
theorem mo356736_totient_N :
    Nat.totient (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831) = 1417467166720000 := by
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11 * 83 * 89 * 101) 191831),
    Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11 * 83 * 89) 101),
    Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11 * 83) 89),
    Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5 * 11) 83),
    Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9 * 5) 11),
    Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 9) 5),
    Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 9),
    Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 11),
    Nat.totient_prime (by norm_num : Nat.Prime 83), Nat.totient_prime (by norm_num : Nat.Prime 89),
    Nat.totient_prime (by norm_num : Nat.Prime 101), Nat.totient_prime mo356736_prime_191831]
  all_goals norm_num

end OMA.S_mo_356736.Pf

open OMA.S_mo_356736.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356736.main) := by
  intro h
  have hd : (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831 +
      Nat.totient (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831)) ∣
      ArithmeticFunction.sigma 1 (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831) := by
    rw [mo356736_totient_N, mo356736_sigma_N]
    norm_num
  have h6 := h (2 ^ 9 * 5 * 11 * 83 * 89 * 101 * 191831) (by norm_num) (by norm_num) hd
  norm_num at h6
