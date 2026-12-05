import Mathlib

namespace OMA.S_mo_260021

/-- For the one-dimensional real case, completing the square factors the
Gaussian integral over the ball [−r,r] into the constant exp(a²/g) times
an integral of the centered Gaussian with shifted argument. This exact
reduction assumes g>0 and does not claim a closed form in arbitrary
dimensions.

Source: https://mathoverflow.net/questions/260021
Formalization: The one-dimensional real integral identity. -/
theorem main : ∀ (g a r : ℝ), 0 < g →
    (∫ x in -r..r, Real.exp (-g*x^2 + 2*a*x)) =
      Real.exp (a^2/g) * (∫ x in -r..r, Real.exp (-g*(x-a/g)^2)) := by
  sorry

end OMA.S_mo_260021