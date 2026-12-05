import Mathlib

/-!
# Link of a power series by the Bernoullis for a Riccati equation to zonotopes?

Source: https://mathoverflow.net/questions/260279
Credit: @yhay81

The question quotes, from Ferraro's book on the history of series, a series solution of
`d²z / z = -x² dx²` (that is `z'' = -x² z`), related to the Riccati equation
`dy = y² dx + x² dx` through `y = -dz / (z dx)`. The series is
`z = 1 - x^4/(3·4) + x^8/(3·4·7·8) - x^12/(3·4·7·8·11·12) + ...`, with denominators
`1, 12, 672, 88704, ...`.

Stated here, with `z` as a formal power series over `ℚ` whose coefficient of `x^(4n)` is
`(-1)^n / ∏_{k=1}^{n} (4k-1)(4k)` and whose other coefficients are `0`:
* `z'' = -x² z`, with `'` the formal derivative;
* `y = -z' / z` (`z` has constant coefficient `1`, so it is invertible) satisfies the Riccati
  equation `y' = y² + x²`;
* the coefficients of `x^4`, `x^8`, `x^12` are `-1/12`, `1/672`, `-1/88704`, as in the question.

Not stated here: the question itself, whether these coefficients keep matching a row of the
OEIS table A060638 (zonotopes) at higher order.
-/

namespace OMA.S_mo_260279

open PowerSeries

/-- The coefficient of `x^m` in the series: `(-1)^n / ∏_{k=1}^{n} (4k-1)(4k)` when `m = 4n`,
and `0` otherwise. -/
noncomputable def coef (m : ℕ) : ℚ :=
  if 4 ∣ m then (-1) ^ (m / 4) / ∏ k ∈ Finset.Icc 1 (m / 4), ((4 * (k : ℚ) - 1) * (4 * k))
  else 0

/-- The series `z = 1 - x^4/(3·4) + x^8/(3·4·7·8) - ...`. -/
noncomputable def z : PowerSeries ℚ := PowerSeries.mk coef

/-- `z'' = -x² z`, `y = -z'/z` solves `y' = y² + x²`, and the first denominators are
`12, 672, 88704`. -/
theorem main :
    d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z) ∧
      d⁄dX ℚ (-(d⁄dX ℚ z) * z⁻¹) = (-(d⁄dX ℚ z) * z⁻¹) ^ 2 + X ^ 2 ∧
      coeff 4 z = -1 / 12 ∧ coeff 8 z = 1 / 672 ∧ coeff 12 z = -1 / 88704 := by
  sorry

end OMA.S_mo_260279
