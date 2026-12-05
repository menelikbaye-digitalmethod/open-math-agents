import Mathlib

/-!
# OEIS A268539: numbers k such that 48k + 25 is a perfect square

Source: https://oeis.org/A268539
Credit: Sudharsan Rajendiran

A268539 lists the numbers `k ≥ 0` such that `48k + 25` is a perfect square:
`0, 2, 3, 7, 17, 25, 28, 38, ...`. Peter Bala conjectured (Jan 15 2025) that the sequence terms are
also the exponents in the expansion of
`Sum_{n >= 0} q^n / Product_{k = 1..2n+1} (1 + q^k) = 1 + q^2 - q^3 - q^7 + q^17 + q^25 - ...`,
i.e. the coefficient of `q^k` in this series is nonzero exactly when `k` is a term.

Conventions: the series is taken in `ℚ⟦X⟧`, with `(1 + X^k)` inverted in the power series ring.
The `n`-th summand has order `n`, so the coefficient of `X^k` of the infinite sum equals the
coefficient of `X^k` of the partial sum over `n ≤ k`; we state the conjecture coefficientwise with
these partial sums. `a n = Nat.nth P (n - 1)` is the sequence itself (offset 1); the conjecture is
stated via the defining property `IsSquare (48 * k + 25)` of its terms. Checked numerically for the
first 700 coefficients.
-/

namespace OMA.S_oeis_a268539

/-- The defining property of the terms: `48k + 25` is a perfect square. -/
def P (k : ℕ) : Prop := IsSquare (48 * k + 25)

/-- A268539(n) (offset 1): the `n`-th number `k ≥ 0` with `48k + 25` a perfect square. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
/-- The partial sum `Sum_{n = 0..m} q^n / Product_{k = 1..2n+1} (1 + q^k)` in `ℚ⟦X⟧`. -/
noncomputable def partialSum (m : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (m + 1), X ^ n * (∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + X ^ k))⁻¹

/-- The coefficient of `q^k` in `Sum_{n >= 0} q^n / Product_{k = 1..2n+1} (1 + q^k)`. -/
noncomputable def c (k : ℕ) : ℚ := PowerSeries.coeff k (partialSum k)

theorem main : ∀ k : ℕ, c k ≠ 0 ↔ P k := by
  sorry

end OMA.S_oeis_a268539
