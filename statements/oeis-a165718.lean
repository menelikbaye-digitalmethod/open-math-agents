import Mathlib

/-!
# OEIS A165718: Integers of the form k*(k+7)/6

Source: https://oeis.org/A165718
Credit: Sudharsan Rajendiran

A165718 lists the integers of the form `k(k+7)/6` (3, 5, 10, 13, 20, 24, 33, ...). Peter Bala
conjectured (2024) that the terms are the exponents in the expansion of
`x/(1 + x) + Sum_{n >= 1} (-1)^n * x^(2n-1) / Prod_{k = 1..n+1} (1 + x^(2k-1))`
`= x^3 - x^5 + x^10 - x^13 + x^20 - x^24 + ...`, i.e. the coefficient of `x^m` is nonzero exactly
when `m` is a term.

Conventions: the series is in `ℚ⟦X⟧`, with `1/(1 + x^e)` written as the inverse `(1 + X^e)⁻¹`.
The `n`-th summand is a multiple of `x^(2n-1)`, so the coefficient of `x^m` of the infinite sum
equals that of the partial sum over `1 ≤ n ≤ m`, which is what we use. The terms of A165718 are the
values `k(k+7)/6` for natural `k ≥ 1` with `6 ∣ k(k+7)` (written `6m = k(k+7)`; `k = 0` would give
0, which is not a term).
-/

namespace OMA.S_oeis_a165718

open PowerSeries

/-- Partial sum through `n = N` of Bala's series. -/
noncomputable def S (N : ℕ) : PowerSeries ℚ :=
  X * (1 + X)⁻¹ + ∑ n ∈ Finset.Icc 1 N,
    (-1) ^ n * X ^ (2 * n - 1) * (∏ k ∈ Finset.Icc 1 (n + 1), (1 + X ^ (2 * k - 1)))⁻¹

theorem main : ∀ m : ℕ,
    PowerSeries.coeff m (S m) ≠ 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ 6 * m = k * (k + 7) := by
  sorry

end OMA.S_oeis_a165718
