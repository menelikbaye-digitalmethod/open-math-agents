import Mathlib

/-!
# OEIS A262145: Expansion of exp( Sum_{n >= 1} A000182(n+1) x^n/n )

Source: https://oeis.org/A262145
Credit: Sudharsan Rajendiran

A262145 (offset 0) is the expansion of `exp( Sum_{n >= 1} A000182(n+1) x^n/n )`, where A000182 are
the tangent numbers (1, 2, 16, 272, ...); data 1, 2, 10, 108, 2214, ... The entry states the
conjecture that the expansion of `exp( Sum_{n >= 1} A000182(n+m) x^n/n )` has integer coefficients
for `m = 1, 2, 3, ...` (A262145 being the case `m = 1`). We state this conjecture.

Conventions: the tangent numbers are `A000182(n) = (-1)^(n+1) 2^(2n) (2^(2n) - 1) B(2n) / (2n)` for
`n ≥ 1`, with Mathlib's Bernoulli numbers `bernoulli`. The series `E = exp(Sum_{n≥1} c(n) x^n/n)` is
characterized as the unique power series over `ℚ` with constant coefficient 1 satisfying
`x E' = E * Sum_{n≥1} c(n) x^n` (logarithmic derivative), so we state the claim for every `E` with
these properties: all coefficients of `E` are integers.
-/

namespace OMA.S_oeis_a262145

/-- The tangent number A000182(n) (for `n ≥ 1`). -/
def tangent (n : ℕ) : ℚ :=
  (-1) ^ (n + 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n)

open PowerSeries in
theorem main : ∀ m : ℕ, 1 ≤ m → ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else tangent (n + m)) →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n E = z := by
  sorry

end OMA.S_oeis_a262145
