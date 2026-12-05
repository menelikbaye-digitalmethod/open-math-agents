import FormalConjectures.Wikipedia.AlmostPerfectNumbers

/-!
# Reduction: almost perfect numbers that are not powers of two

The even almost perfect numbers are classified through the divisor-sum
splitting `almostPerfect_two_pow_mul_iff`: an even candidate `2 ^ a * m`
with odd part `m > 1` would satisfy an equation in `m` alone. The first
hypothesis excludes that equation, the second asks for an odd almost
perfect number larger than one, and `main` combines them.
-/

open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1

/-- The geometric sum of the first `k + 1` powers of two. -/
theorem sum_range_two_pow (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ j = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

/-- Every power of two is almost perfect: the divisor sum of `2 ^ k` is
`2 ^ (k + 1) - 1`, so `1 + σ 1 (2 ^ k) = 2 * 2 ^ k`. This is the classical
infinite family of almost perfect numbers. -/
theorem almostPerfect_two_pow (k : ℕ) :
    AlmostPerfectNumbers.AlmostPerfect (2 ^ k) := by
  unfold AlmostPerfectNumbers.AlmostPerfect
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    sum_range_two_pow]
  have h : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [pow_succ']
  omega

/-- Splitting a number as `2 ^ a * m` with `m` odd: multiplicativity of the
divisor sum together with the geometric sum for the two-part reduces the
almost perfect equation to a single equation in the odd part alone. -/
theorem almostPerfect_two_pow_mul_iff {a m : ℕ} (hm : Odd m) :
    AlmostPerfectNumbers.AlmostPerfect (2 ^ a * m) ↔
      1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) := by
  have hnotdvd : ¬ 2 ∣ m := fun h =>
    Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)
  have h2m : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnotdvd
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a h2m
  unfold AlmostPerfectNumbers.AlmostPerfect
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    sum_range_two_pow]

/-- An odd number greater than one is not a power of two. -/
theorem not_exists_pow_two_of_odd {n : ℕ} (hodd : Odd n) (hn : 1 < n) :
    ¬ ∃ k : ℕ, n = 2 ^ k := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => simp at hn
  | succ k =>
    exact Nat.not_even_iff_odd.mpr hodd ⟨2 ^ k, by rw [pow_succ]; ring⟩

/-- No even almost perfect number has an odd part larger than one: after the
splitting of `almostPerfect_two_pow_mul_iff`, the odd part `m > 1` of an even
candidate `2 ^ a * m` (with `a ≥ 1`) would have to satisfy
`1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)`, and this hypothesis says
that equation has no solution. Combined with the computation
`almostPerfect_two_pow` this is the statement that the even almost perfect
numbers are exactly the powers of two. -/
def H1 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

/-- An odd almost perfect number larger than one exists. This is the
remaining core of the conjecture: an almost perfect number that is neither
even nor a power of two must be odd, and no odd example is known. -/
def H2 : Prop :=
  ∃ n : ℕ, AlmostPerfectNumbers.AlmostPerfect n ∧ Odd n ∧ 1 < n

theorem main : H1 → H2 → type_of% @AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two := by
  intro h1 h2
  obtain ⟨n, hap, hodd, hn1⟩ := h2
  -- Classification of the even case: if `k` is even and almost perfect,
  -- write `k = 2 ^ a * m` with `m` odd. If `m > 1` the divisor-sum splitting
  -- contradicts `h1`, so `m = 1` and `k` is a power of two.
  have hclass : ∀ k : ℕ, AlmostPerfectNumbers.AlmostPerfect k → Even k →
      ∃ e : ℕ, k = 2 ^ e := by
    intro k hk hev
    have hk0 : k ≠ 0 := by
      rintro rfl
      unfold AlmostPerfectNumbers.AlmostPerfect at hk
      simp at hk
    obtain ⟨a, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hk0
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, pow_zero, one_mul] at hkm
        rw [hkm] at hev
        exact absurd hev (Nat.not_even_iff_odd.mpr hm)
      · exact h
    by_cases hm1 : m = 1
    · exact ⟨a, by rw [hkm, hm1, mul_one]⟩
    · exfalso
      have hmpos : 0 < m := hm.pos
      have hmgt : 1 < m := by omega
      rw [hkm] at hk
      exact h1 a m ha hm hmgt ((almostPerfect_two_pow_mul_iff hm).mp hk)
  refine ⟨n, hap, ?_⟩
  by_cases hev : Even n
  · obtain ⟨e, he⟩ := hclass n hap hev
    exact absurd ⟨e, he⟩ (not_exists_pow_two_of_odd hodd hn1)
  · exact not_exists_pow_two_of_odd hodd hn1

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1
