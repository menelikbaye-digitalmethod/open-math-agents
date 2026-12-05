import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# An almost continuous map from the `n`-dimensional ball to the unit circle

Source: https://mathoverflow.net/questions/257399
Credit: @yhay81

The question defines, for points `a, b` of the unit circle `S¹ ⊂ ℂ`, the distance `e(a, b)` as
the absolute value of the smallest angle between `a` and `b`, divided by `2π`, and gives the
example `e(exp(iπ/4), (0, -1)) = 3π/4`.

Here the smallest angle between `a` and `b` on the unit circle is written as `|arg(b / a)|`
(with Mathlib's `Complex.arg` in `(-π, π]`), so `e(a, b) = |arg(b / a)| / (2π)`, and the point
`(0, -1)` is `-i`. The example as written is stated; it is false: the angle is `3π/4`, so
`e(exp(iπ/4), -i) = 3/8`.

Not stated here: the remark that `e` is a metric on `S¹`, and the question itself (a map from
the ball `Bⁿ` to `S¹`, continuous except at few points, spreading points evenly).
-/

namespace OMA.S_mo_257399

open Complex

/-- `e(a, b)`: the smallest angle between `a` and `b`, divided by `2π`. -/
noncomputable def e (a b : ℂ) : ℝ := |arg (b / a)| / (2 * Real.pi)

/-- The question's example: `e(exp(iπ/4), (0, -1)) = 3π/4`. -/
theorem main : e (exp (Real.pi / 4 * I)) (-I) = 3 * Real.pi / 4 := by
  sorry

end OMA.S_mo_257399
