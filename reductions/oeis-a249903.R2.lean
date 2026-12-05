import OMAStatements.S_oeis_a249903

/-!
# Reduction R2 for oeis-a249903

`H1`: if `σ(n)` is prime then `n` is a prime power.
`H2`: if `n > 2` and `2n - 1`, `2n + 1` are both prime then `3 ∣ n`.
Together they force `n = 2` or `n = 3 ^ a`; the cases `a ≤ 2` are computed here
(`a = 2` gives `n = 9`), and `H3` is the remaining family `n = 3 ^ a`, `a ≥ 3`.
-/

namespace OMA.R_oeis_a249903_R2

/-- If `σ(n)` is prime, `n` is a prime power. -/
def H1 : Prop :=
  ∀ n : ℕ, (ArithmeticFunction.sigma 1 n).Prime → ∃ p a : ℕ, p.Prime ∧ n = p ^ a

/-- A twin prime pair `2n - 1, 2n + 1` with `n > 2` has `3 ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → (2 * n - 1).Prime → (2 * n + 1).Prime → 3 ∣ n

/-- The family `n = 3 ^ a`, `a ≥ 3`. -/
def H3 : Prop :=
  ∀ a : ℕ, 3 ≤ a →
    ¬ ((2 * 3 ^ a - 1).Prime ∧ (2 * 3 ^ a + 1).Prime ∧ (ArithmeticFunction.sigma 1 (3 ^ a)).Prime)

theorem sigma_two : ArithmeticFunction.sigma 1 2 = 3 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
  simpa [Finset.sum_range_succ] using this

theorem sigma_three : ArithmeticFunction.sigma 1 3 = 4 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_three
  simpa [Finset.sum_range_succ] using this

theorem sigma_nine : ArithmeticFunction.sigma 1 9 = 13 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) Nat.prime_three
  simpa [Finset.sum_range_succ] using this

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249903.main := by
  intro h1 h2 h3 n
  constructor
  · rintro ⟨hp1, hp2, hs⟩
    by_cases hn : n ≤ 2
    · interval_cases n
      · exact absurd hp1 (by norm_num)
      · simp at hs
        exact absurd hs (by norm_num)
      · exact Or.inl rfl
    · push Not at hn
      have h3n := h2 n hn hp1 hp2
      obtain ⟨p, a, hp, rfl⟩ := h1 _ hs
      have hp3 : p = 3 := by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3n)
        exact this.symm
      subst hp3
      rcases Nat.lt_or_ge a 3 with ha | ha
      · interval_cases a
        · norm_num at hn
        · rw [pow_one, sigma_three] at hs
          exact absurd hs (by norm_num)
        · right; norm_num
      · exact absurd ⟨hp1, hp2, hs⟩ (h3 a ha)
  · rintro (rfl | rfl)
    · rw [sigma_two]; norm_num
    · rw [sigma_nine]; norm_num

end OMA.R_oeis_a249903_R2
