import Mathlib

/-!
# A143020: A recurrence for the distance sum in noncrossing graphs

Source: https://oeis.org/A143020 (R. J. Mathar's recurrence, 2018).
Formalization: @sarveshkapre.
For the source branch `g = X * (1+h)`, the connected-graph equation is
`h * (1-h) = X * (1+h)^3` with `h` of constant term zero. The ordinary
series for the distance sum given in the OEIS entry is `g*(g-X)/X`,
equivalently `X * (h+h^2)`. Flajolet and Noy derive the equation for
`g` in "Analytic combinatorics of non-crossing configurations" (1999),
Eq. (17), DOI 10.1016/S0012-365X(98)00372-0.

The recurrence begins at `n = 4` because the source offset is 2 and the
formula includes the term two places back.
-/

namespace OMA.S_oeis_a143020

open PowerSeries
open scoped PowerSeries

abbrev Series := PowerSeries ℚ

noncomputable def parameter : Series := X * (1 - X) * (((1 + X : Series)^3)⁻¹)

noncomputable def branch : Series := parameter.substInvOfIsUnit (by
  have h : coeff 1 parameter = 1 := by
    rw [parameter, mul_assoc, coeff_succ_X_mul]
    simp [coeff_zero_eq_constantCoeff_apply]
  rw [h]
  exact isUnit_one)

noncomputable def distanceSeries : Series := X * (branch + branch^2)
noncomputable def distanceSum (n : ℕ) : ℚ := coeff n distanceSeries

theorem main : ∀ n : ℕ, 4 ≤ n →
    -((n : ℚ)-1)*((n : ℚ)+1)*(39*(n : ℚ)^2-136*n+60)*distanceSum n
    + 60*(-18*(n : ℚ)^2+57*n-7)*distanceSum (n-1)
    + 12*(3*(n : ℚ)-7)*(3*n-8)*(39*(n : ℚ)^2-58*n-37)*distanceSum (n-2) = 0 := by
  sorry

end OMA.S_oeis_a143020
