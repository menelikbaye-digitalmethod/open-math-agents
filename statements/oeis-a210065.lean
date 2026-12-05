import Mathlib

/-!
# OEIS A210065: expansion of phi(q^2)/phi(q), evaluated at q = exp(-Pi)

Source: https://oeis.org/A210065
Credit: Sudharsan Rajendiran

A210065 (offset 0) is the expansion of `phi(q^2)/phi(q)` in powers of `q`, where
`phi(q) = Sum_{n in ℤ} q^(n^2)` is a Ramanujan theta function: 1, -2, 6, -12, 22, ... Simon Plouffe
conjectured (Sep 09 2025): `Sum_{k>=0} a(k)/exp(k Pi) = (1/2) (2 + sqrt 2)^(1/2)` (A144981).
We state this conjecture as a `HasSum` statement in `ℝ`.

Conventions: `theta d` is the power series `phi(q^d) = 1 + 2 Σ_{m≥1} q^(d m^2)` over `ℚ`, and
`a k` is the coefficient of `q^k` in `theta 2 * (theta 1)⁻¹` (the inverse exists since the
constant coefficient is `1`).
-/

namespace OMA.S_oeis_a210065

open Classical in
/-- `phi(q^d) = 1 + 2 Σ_{m≥1} q^(d m^2)` as a power series over `ℚ`. -/
noncomputable def theta (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if ∃ m : ℕ, 0 < m ∧ n = d * m ^ 2 then 2 else 0

/-- A210065(k): the coefficient of `q^k` in `phi(q^2)/phi(q)`. -/
noncomputable def a (k : ℕ) : ℚ := PowerSeries.coeff k (theta 2 * (theta 1)⁻¹)

theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) * Real.exp (-(k * Real.pi)))
      (Real.sqrt (2 + Real.sqrt 2) / 2) := by
  sorry

end OMA.S_oeis_a210065
