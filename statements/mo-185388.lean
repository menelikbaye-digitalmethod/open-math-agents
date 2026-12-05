import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The zeta function and classical mechanics

Source: https://mathoverflow.net/questions/185388
Credit: @yhay81

Comparing a plot of `ζ(1/2 + iy)` with a limaçon, the question considers the curve
`x(t) = cos t + cos 2t + 1`, `y(t) = sin t + sin 2t` and states that the real solutions `t` of

  `2 (x'(t)^2 + y'(t)^2)^(3/2) / |x'(t) y''(t) - x''(t) y'(t)| = √(x'(t)^2 + y'(t)^2)`

are "clearly" `t = 2πn - arccos(-5/4)` (and a second family). Since `-5/4 ∉ [-1, 1]`, these are
not real numbers.

The real solution set is stated here: with `x', y', x'', y''` the derivatives of `x` and `y`
(written out explicitly, and shown to be the derivatives), the equation holds for a real `t`
exactly when `cos t = -1/2`, i.e. `t = ±2π/3 + 2πn`. In particular no real `t` satisfies
`cos t = -5/4`, so the solutions given in the question are not the real solutions.

Not stated here: the formula for the zeta zeros from the paper of França and LeClair, and the
rest of the comparison with the limaçon.
-/

namespace OMA.S_mo_185388

/-- `x(t) = cos t + cos 2t + 1`. -/
noncomputable def x (t : ℝ) : ℝ := Real.cos t + Real.cos (2 * t) + 1
/-- `y(t) = sin t + sin 2t`. -/
noncomputable def y (t : ℝ) : ℝ := Real.sin t + Real.sin (2 * t)
/-- `x'`. -/
noncomputable def x1 (t : ℝ) : ℝ := -Real.sin t - 2 * Real.sin (2 * t)
/-- `y'`. -/
noncomputable def y1 (t : ℝ) : ℝ := Real.cos t + 2 * Real.cos (2 * t)
/-- `x''`. -/
noncomputable def x2 (t : ℝ) : ℝ := -Real.cos t - 4 * Real.cos (2 * t)
/-- `y''`. -/
noncomputable def y2 (t : ℝ) : ℝ := -Real.sin t - 4 * Real.sin (2 * t)

/-- `x1, y1, x2, y2` are the first and second derivatives, and the equation of the question
holds exactly when `cos t = -1/2`. -/
theorem main :
    (∀ t, HasDerivAt x (x1 t) t ∧ HasDerivAt y (y1 t) t ∧ HasDerivAt x1 (x2 t) t ∧
      HasDerivAt y1 (y2 t) t) ∧
    ∀ t : ℝ,
      (2 * (x1 t ^ 2 + y1 t ^ 2) ^ (3 / 2 : ℝ) / |x1 t * y2 t - x2 t * y1 t| =
          Real.sqrt (x1 t ^ 2 + y1 t ^ 2) ↔ Real.cos t = -1 / 2) := by
  sorry

end OMA.S_mo_185388
