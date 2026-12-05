import Mathlib

/-!
# OEIS A227582: Expansion of (2+3x+2x^2+2x^3+3x^4+x^5-x^6)/(1-2x+x^2-x^5+2x^6-x^7)

Source: https://oeis.org/A227582
Credit: Sudharsan Rajendiran

A227582(n), for `n ≥ 1`, is the coefficient of `x^(n-1)` in the power series expansion of
`(2+3x+2x^2+2x^3+3x^4+x^5-x^6)/(1-2x+x^2-x^5+2x^6-x^7)` (offset 1, so `a(1) = 2`).
Clark Kimberling conjectured (in A227581, July 2013) that
`a(n) = floor(1/(2 H(n) - H(n^2 + n - 1) - g))` for all `n ≥ 1`, where `H` denotes the harmonic
numbers and `g` is the Euler-Mascheroni constant.

Conventions: the expansion is taken in `ℚ⟦X⟧` using the power series inverse of the denominator
(which has constant term `1`); `H` is Mathlib's `harmonic` cast to `ℝ`, and `g` is
`Real.eulerMascheroniConstant`.
-/

namespace OMA.S_oeis_a227582

open PowerSeries in
/-- The generating function `(2+3x+2x^2+2x^3+3x^4+x^5-x^6)/(1-2x+x^2-x^5+2x^6-x^7)` in `ℚ⟦X⟧`. -/
noncomputable def gf : PowerSeries ℚ :=
  (2 + 3 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + X ^ 5 - X ^ 6) *
    (1 - 2 * X + X ^ 2 - X ^ 5 + 2 * X ^ 6 - X ^ 7)⁻¹

/-- A227582(n) for `n ≥ 1`: the coefficient of `x^(n-1)` in `gf`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff (n - 1) gf

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((⌊1 / (2 * (harmonic n : ℝ) - (harmonic (n ^ 2 + n - 1) : ℝ) -
        Real.eulerMascheroniConstant)⌋ : ℤ) : ℚ) = a n := by
  sorry

end OMA.S_oeis_a227582
