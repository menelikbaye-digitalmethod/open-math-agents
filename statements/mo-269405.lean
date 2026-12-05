import Mathlib

/-!
# Interesting approximate identity

Source: https://mathoverflow.net/questions/269405
Credit: @stoyanov-x

The source asks whether the following approximate identity has an explanation:

  integral from 0 to 1 of x^2 (pi - x) / (pi sin x)
    is approximately sin(13 pi / 46) - sin(6 pi / 53),

to a relative precision of 3 * 10^(-10).  We formalize the numerical assertion.
As usual, `relativeError` is the absolute error divided by the absolute value of
the comparison value.
-/

open scoped Interval

namespace OMA.S_mo_269405

/-- The integral appearing in the near-identity.  At the removable endpoint `x = 0`,
Lean's real division gives the continuous extension value zero. -/
noncomputable def integralValue : ℝ :=
  ∫ x in (0 : ℝ)..1,
    x ^ 2 * (Real.pi - x) / (Real.pi * Real.sin x)

/-- The trigonometric comparison value in the source. -/
noncomputable def comparisonValue : ℝ :=
  Real.sin (13 * Real.pi / 46) - Real.sin (6 * Real.pi / 53)

/-- Relative error between the two quantities. -/
noncomputable def relativeError : ℝ :=
  |integralValue - comparisonValue| / |comparisonValue|

/-- The numerical near-identity stated in the source. -/
theorem main : relativeError ≤ 3 * 10 ^ (-10 : ℤ) := by
  sorry

end OMA.S_mo_269405