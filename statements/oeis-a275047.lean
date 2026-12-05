import Mathlib

/-!
# OEIS A275047: diagonal of 1/(1 - (1+w)(xy + xz + yz)), and its iterated exp-diagonal family

Source: https://oeis.org/A275047
Credit: Sudharsan Rajendiran

A275047 (offset 0) is the diagonal of the rational function `1/(1 - (1+w)(xy + xz + yz))`
(even-indexed terms only); `a(n) = binomial(3n, n)^2 * binomial(2n, n)`: 1, 18, 1350, 141120, ...
(Straub's supercongruences for `a` itself are proved.) Peter Bala (Jun 22 2023) inductively defines
a family of sequences `{a(i,n) : n ≥ 0}`, `i ≥ 1`, by `a(1,n) = a(n)` and, for `i ≥ 2`,
`a(i,n) = [x^n] (exp(Sum_{k≥1} a(i-1,k) x^k/k))^n`, and conjectures that the sequences
`{a(i,n)}`, `i ≥ 2`, also satisfy the supercongruences `u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` for
all primes `p ≥ 5` and positive integers `n` and `r`. We state this conjecture.

Conventions: `A i n` stands for `a(i,n)` (values in `ℚ`) and `E i` for the power series
`exp(Σ_{k≥1} a(i,k) x^k/k)` over `ℚ`, characterized as the unique series with constant coefficient
`1` and `x E' = E * Σ_{k≥1} a(i,k) x^k` (logarithmic derivative). These hypotheses determine `A`
and `E` uniquely, and we state the claim for any `A`, `E` satisfying them. The congruence is stated
in `ℚ` as: the difference is `p^(3r)` times an integer. We use the closed form for `a(1, n)`.
-/

namespace OMA.S_oeis_a275047

/-- A275047(n) = binomial(3n, n)^2 * binomial(2n, n). -/
def base (n : ℕ) : ℚ := ((3 * n).choose n : ℚ) ^ 2 * ((2 * n).choose n : ℚ)

open PowerSeries in
theorem main : ∀ (A : ℕ → ℕ → ℚ) (E : ℕ → PowerSeries ℚ),
    (∀ n : ℕ, A 1 n = base n) →
    (∀ i : ℕ, 1 ≤ i → constantCoeff (E i) = 1 ∧
      X * derivative ℚ (E i) = E i * (PowerSeries.mk fun k => if k = 0 then 0 else A i k)) →
    (∀ i n : ℕ, 1 ≤ i → A (i + 1) n = coeff n ((E i) ^ n)) →
    ∀ i : ℕ, 2 ≤ i → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      ∃ m : ℤ, A i (n * p ^ r) - A i (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m := by
  sorry

end OMA.S_oeis_a275047
