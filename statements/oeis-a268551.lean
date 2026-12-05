import Mathlib

/-!
# OEIS A268551: Diagonal of 1/(1 - x + y + z + x y + x z - y z + x y z)

Source: https://oeis.org/A268551
Credit: Sudharsan Rajendiran

A268551(n) is the coefficient of `x^n y^n z^n` in the power series expansion of the rational
function `1/(1 - x + y + z + x y + x z - y z + x y z)` (offset 0; data 1, 11, 325, 11711, ...).
R. J. Mathar conjectured (Mar 10 2016) the holonomic recurrence
`n^2 (n-2) a(n) + (-50 n^3 + 149 n^2 - 109 n + 21) a(n-1) - (2n-3)(51 n^2 - 153 n + 91) a(n-2)
 + (-50 n^3 + 301 n^2 - 565 n + 315) a(n-3) + (n-1)(n-3)^2 a(n-4) = 0`.
We state it for all `n ≥ 4` (so that all indices are natural numbers).

Conventions: the three variables are `X 0, X 1, X 2` in `MvPowerSeries (Fin 3) ℚ`; the denominator
has constant coefficient 1, so its inverse is the usual power-series inverse. The diagonal coefficient
is the coefficient of the monomial `single 0 n + single 1 n + single 2 n`. This coefficient is an
integer, so we take `a : ℕ → ℚ` and state the recurrence over `ℚ` with integer polynomial coefficients.
-/

namespace OMA.S_oeis_a268551

open MvPowerSeries in
/-- The denominator `1 - x + y + z + x y + x z - y z + x y z` with `x, y, z = X 0, X 1, X 2`. -/
noncomputable def den : MvPowerSeries (Fin 3) ℚ :=
  1 - X 0 + X 1 + X 2 + X 0 * X 1 + X 0 * X 2 - X 1 * X 2 + X 0 * X 1 * X 2

/-- A268551(n): the coefficient of `x^n y^n z^n` in `1 / den`. -/
noncomputable def a (n : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n) den⁻¹

theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) ^ 2 * ((n : ℚ) - 2) * a n
      + (-50 * (n : ℚ) ^ 3 + 149 * (n : ℚ) ^ 2 - 109 * n + 21) * a (n - 1)
      - (2 * (n : ℚ) - 3) * (51 * (n : ℚ) ^ 2 - 153 * n + 91) * a (n - 2)
      + (-50 * (n : ℚ) ^ 3 + 301 * (n : ℚ) ^ 2 - 565 * n + 315) * a (n - 3)
      + ((n : ℚ) - 1) * ((n : ℚ) - 3) ^ 2 * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a268551
