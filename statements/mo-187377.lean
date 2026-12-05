import Mathlib

/-!
# Generating Function of distinct way of partitioned square sums of positive integers

Source: https://mathoverflow.net/questions/187377 (Mathlover, 2014).
Credit: @yhay81

The question writes the generating function of partitions into squares as
`1 / ∏_{k ≥ 1} (1 - q^(k^2))` and asks for a sum formula for `∏_{k ≥ 1} (1 - q^(k^2))` like
Euler's pentagonal number theorem `∏_{k ≥ 1} (1 - q^k) = ∑_{n ∈ ℤ} (-1)^n q^(n(3n-1)/2)`,
a signed sum of distinct powers of `q`. In the comments the asker states the expectation
behind this: that the coefficients of the product are `+1` or `-1` (or `0`), as for Euler's
function. That precise claim is stated here: every coefficient of `∏_{k ≥ 1} (1 - q^(k^2))`
lies in `{-1, 0, 1}`.

The coefficient of `q^n` in the infinite product only depends on the factors with
`k^2 ≤ n`, so it is the coefficient of `X^n` in the polynomial
`∏_{k = 1}^{n} (1 - X^(k^2))` (the factors with `k > n` change nothing below degree `n + 1`).

Not stated here: whether some other closed sum formula (not of Euler's signed-monomial
shape) exists, which is not a precise question.
-/

namespace OMA.S_mo_187377

open Polynomial

/-- Every coefficient of `∏_{k ≥ 1} (1 - q^(k^2))` is `-1`, `0` or `1`. -/
theorem main :
    ∀ n : ℕ, (∏ k ∈ Finset.Icc 1 n, (1 - X ^ (k ^ 2) : ℤ[X])).coeff n ∈ ({-1, 0, 1} : Set ℤ) := by
  sorry

end OMA.S_mo_187377
