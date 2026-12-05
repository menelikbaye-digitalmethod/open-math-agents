import Mathlib

/-!
# OEIS A128059: numerator((2n-1)^2/(2(2n)!))

Source: https://oeis.org/A128059
Credit: Sudharsan Rajendiran

A128059(n) = numerator((2n-1)^2/(2*(2n)!)) for `n ≥ 0`. Yalcin Aktar conjectured (Jul 23 2008) that
`a(n) = denominator(f(n-1))`, where
`f(n) = lcm(2,3,...,n) * Sum_{k=0..n} frac(Bernoulli(2k)) * binomial(n+k,k)`.
We state this for every `n ≥ 1`.

Conventions: the numerator and denominator are those of the reduced rational (`Rat.num`, `Rat.den`);
`lcm(2,...,n)` is `(Finset.Icc 2 n).lcm id` (equal to `1` for `n ≤ 1`); `Bernoulli` is Mathlib's
`bernoulli` (only even indices occur, so the sign convention for `B_1` is irrelevant); `frac` is
`Int.fract` (`x - floor x`). Using the truncated fractional part instead changes `f(n)` by an integer
only, so the denominator is the same.
-/

namespace OMA.S_oeis_a128059

/-- A128059(n): the numerator of `(2n-1)^2/(2*(2n)!)`. -/
def a (n : ℕ) : ℤ :=
  (((2 * (n : ℚ) - 1) ^ 2) / (2 * ((2 * n).factorial : ℚ))).num

/-- `f(n) = lcm(2,...,n) * Sum_{k=0..n} frac(Bernoulli(2k)) * binomial(n+k,k)`. -/
noncomputable def f (n : ℕ) : ℚ :=
  (((Finset.Icc 2 n).lcm id : ℕ) : ℚ) *
    ∑ k ∈ Finset.range (n + 1), Int.fract (bernoulli (2 * k)) * ((n + k).choose k : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → ((f (n - 1)).den : ℤ) = a n := by
  sorry

end OMA.S_oeis_a128059
