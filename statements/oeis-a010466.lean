import Mathlib

/-!
# A010466: Plouffe's series for the square root of 8

Source: https://oeis.org/A010466

A010466: Decimal expansion of square root of 8.

Conjecture (Simon Plouffe, Sep 09 2025): Equals Sum_{k>=0} A210067(k) / exp(k*Pi).

A210067 (offset 0): Expansion of (phi(-q) / phi(q^2))^2 in powers of q where phi() is a Ramanujan
theta function. Data 1, -4, 0, 16, 0, -56, 0, 160, 0, -404, ...

Conventions:
* `phi(q) = Sum_{n in ℤ} q^(n^2)`, so its `n`-th coefficient `t n` is the number of integers `m`
  with `m^2 = n`: 1 for `n = 0`, 2 for a positive square, 0 otherwise. Then `phi(-q)` has `n`-th
  coefficient `(-1)^n * t n`, and `phi(q^2)` has `n`-th coefficient `t (n / 2)` for even `n` and 0
  for odd `n`.
* A210067 is the coefficient sequence of the formal power series `(phi(-q) * phi(q^2)⁻¹)^2` over
  `ℝ` (`phi(q^2)` has constant term 1, so it is invertible).
* The constant is the square root of 8, `Real.sqrt 8`, whose decimal expansion A010466 is.
* The identity is stated as `HasSum`: the series Sum_{k>=0} A210067(k) / exp(k*Pi) converges to
  `Real.sqrt 8`.
-/

namespace OMA.S_oeis_a010466

/-- Coefficients of `phi(q) = Sum_{n in ℤ} q^(n^2)`. -/
def t (n : ℕ) : ℝ := if n = 0 then 1 else if Nat.sqrt n * Nat.sqrt n = n then 2 else 0

/-- The power series `phi(-q)`. -/
noncomputable def phiNeg : PowerSeries ℝ := PowerSeries.mk fun n => (-1) ^ n * t n

/-- The power series `phi(q^2)`. -/
noncomputable def phiSq : PowerSeries ℝ := PowerSeries.mk fun n => if n % 2 = 0 then t (n / 2) else 0

/-- A210067(k), the `k`-th coefficient of `(phi(-q) / phi(q^2))^2`. -/
noncomputable def A210067 (k : ℕ) : ℝ :=
  PowerSeries.coeff k ((phiNeg * phiSq⁻¹) ^ 2)

/-- Plouffe's conjecture in A010466: `sqrt 8 = Sum_{k>=0} A210067(k) / exp(k*Pi)`. -/
theorem main :
    HasSum (fun k : ℕ => A210067 k / Real.exp (k * Real.pi)) (Real.sqrt 8) := by
  sorry

end OMA.S_oeis_a010466
