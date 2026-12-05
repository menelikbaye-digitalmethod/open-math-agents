import Mathlib

/-!
# A231352: G.f.: Sum_{n>=0} x^n * Product_{k=1..n} (k - x) / (1 - k*x + x^2).

Source: https://oeis.org/A231352
Credit: @Squee451

Data (offset 0): 1, 1, 2, 8, 50, 382, 3434, 35694, 421682, 5582158, 81860978, 1317457646, ...

Conjecture (Peter Bala, Jul 12 2025, in the entry's formula section):
G.f. = 1/2 + (1/2)*Sum_{n >= 0} (2*x)^n * Product_{k = 1..n} (k - x)/(1 + k*x).

Conventions.
* Everything is a formal power series over ℚ; `1 - k*x + x^2` and `1 + k*x` have constant
  coefficient 1, so their inverses are power series.
* The n-th summand of either sum is divisible by `x^n`, so the coefficient of `x^m` in each infinite
  sum is already the coefficient in the partial sum over `n ≤ N` for any `N ≥ m`. The statement
  compares these coefficients: for `m ≤ N`, the coefficient of `x^m` in twice the first partial sum
  equals the coefficient in `1 +` the second partial sum (the identity multiplied by 2).
-/

namespace OMA.S_oeis_a231352

open PowerSeries

/-- The n-th summand of the generating function in the title. -/
noncomputable def titleTerm (n : ℕ) : PowerSeries ℚ :=
  X ^ n * ∏ k ∈ Finset.Icc 1 n, (((k : PowerSeries ℚ) - X) * (1 - (k : PowerSeries ℚ) * X + X ^ 2)⁻¹)

/-- The n-th summand of the conjectured expression. -/
noncomputable def conjTerm (n : ℕ) : PowerSeries ℚ :=
  (2 * X) ^ n * ∏ k ∈ Finset.Icc 1 n, (((k : PowerSeries ℚ) - X) * (1 + (k : PowerSeries ℚ) * X)⁻¹)

theorem main : ∀ m N : ℕ, m ≤ N →
    coeff m (2 * ∑ n ∈ Finset.range (N + 1), titleTerm n) =
      coeff m (1 + ∑ n ∈ Finset.range (N + 1), conjTerm n) := by
  sorry

end OMA.S_oeis_a231352
