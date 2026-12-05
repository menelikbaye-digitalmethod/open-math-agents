import OMAStatements.S_oeis_a342957

open OMA.S_oeis_a342957

private theorem omega_two_pow (n : ℕ) : ArithmeticFunction.cardFactors (2 ^ n) = n := by
  rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
    mul_one]

private theorem a_isLeast (n : ℕ) :
    IsLeast { k : ℕ | 0 < k ∧ A342956 k = n } (a n) := by
  have nonempty : ({ k : ℕ | 0 < k ∧ A342956 k = n } : Set ℕ).Nonempty := by
    cases n with
    | zero => exact ⟨1, Nat.one_pos, by simp [A342956]⟩
    | succ m =>
      refine ⟨2 ^ (2 ^ m), by positivity, ?_⟩
      rw [A342956, Nat.prime_two.primeFactorsList_pow, List.sum_replicate, Nat.nsmul_eq_mul,
        ← pow_succ, omega_two_pow]
  exact ⟨Nat.sInf_mem nonempty, fun k hk => Nat.sInf_le hk⟩

private theorem half_power (n : ℕ) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  calc
    2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
    _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  constructor
  · intro n p q hp hq hsum
    have hvalue : A342956 (p * q) = n := by
      have hfactorSum :
          (p * q).primeFactorsList.sum = p + q := by
        simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using
          (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq
      rw [A342956, hfactorSum, ← hsum, omega_two_pow]
    refine ⟨hvalue, (a_isLeast n).2 ⟨mul_pos hp.pos hq.pos, hvalue⟩, ?_⟩
    have hn : 2 ≤ n := by
      by_contra! h
      have hsmall : 2 ^ n ≤ (2 : ℕ) ^ 1 :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      omega
    have hexp : (n - 1) * 2 = 2 * n - 2 := by omega
    have hfour : 4 * (p * q) ≤ 4 * 2 ^ (2 * n - 2) := calc
      4 * (p * q) = 4 * p * q := by rw [mul_assoc]
      _ ≤ (p + q) ^ 2 := four_mul_le_sq_add p q
      _ = 4 * 2 ^ (2 * n - 2) := by
        rw [← hsum, half_power n (by omega), mul_pow, ← pow_mul, hexp]
        rfl
    omega
  · intro goldbach n hn
    have hlarge : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right Nat.zero_lt_two hn
    exact goldbach (2 ^ n) (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
