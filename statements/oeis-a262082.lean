import Mathlib

/-!
# OEIS A262082: coefficients of P(n,x) = 1 + x P^n + x^2 P^(2n) + x^3 P^(3n)

Source: https://oeis.org/A262082
Credit: Sudharsan Rajendiran

A262082 is the array of coefficients `A(n, k)` of the power series
`P(n, x) = Sum_{k>=0} A(n, k) x^k` satisfying
`P(n, x) = 1 + x P(n, x)^n + x^2 P(n, x)^(2n) + x^3 P(n, x)^(3n)` for `n ≥ 0`.
Werner Schulte (Sep 2015) conjectured
`A(n, k) = 1/(n k + 1) * Sum_{j=0..k} (-2)^j binomial(n k + 1, j) binomial(3 n k + 3 - 2 j, k - j)`
for `n, k ≥ 0`, and that the coefficients `B(m, n, k)` of `P(n, x)^m` are
`m/(n k + m) * Sum_{j=0..k} (-2)^j binomial(n k + m, j) binomial(3 n k + 3 m - 2 j, k - j)`
for `m > 0`, `n > 0`, `k ≥ 0`. We state both. (The conjectured exp-formula in the entry is
omitted: as printed it lacks the powers of `x`.)

Conventions: the series is in `ℚ⟦X⟧`; `P` is any series satisfying the functional equation,
which determines it uniquely (the coefficient of `x^k` on the right depends only on coefficients
of `P` below `k`), so the theorem quantifies over such `P`. In the binomials, natural-number
subtraction is harmless: whenever `binomial(n k + m, j) ≠ 0` we have `j ≤ n k + m`, so
`3 n k + 3 m - 2 j ≥ 0`, and `j ≤ k` throughout.
-/

namespace OMA.S_oeis_a262082

/-- Conjectured `B(m, n, k)`; `A(n, k) = B(1, n, k)`. -/
def B (m n k : ℕ) : ℚ :=
  (m : ℚ) / (n * k + m) * ∑ j ∈ Finset.range (k + 1),
    (-2 : ℚ) ^ j * ((n * k + m).choose j : ℚ) * ((3 * n * k + 3 * m - 2 * j).choose (k - j) : ℚ)

open PowerSeries in
theorem main : ∀ n : ℕ, ∀ P : PowerSeries ℚ,
    P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n) →
      (∀ k : ℕ, coeff k P = 1 / ((n * k + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.range (k + 1),
        (-2 : ℚ) ^ j * ((n * k + 1).choose j : ℚ) * ((3 * n * k + 3 - 2 * j).choose (k - j) : ℚ)) ∧
      (0 < n → ∀ m : ℕ, 0 < m → ∀ k : ℕ, coeff k (P ^ m) = B m n k) := by
  sorry

end OMA.S_oeis_a262082
