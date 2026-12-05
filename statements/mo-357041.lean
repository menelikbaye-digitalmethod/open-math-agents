import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt

namespace OMA.S_mo_357041

/-- The closed parallelogram spanned by vectors `u` and `v` based at `p`. -/
def parallelogram (p u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ q = p + s • u + t • v}

/-- The closed triangle with vertices `a`, `b`, and `c`. -/
def triangle (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))

/--
Suppose a parallelogram in the plane has area `1` and a triangle in the plane also has area `1`.
What is the minimum possible area of the convex hull of the union of the parallelogram and the
triangle? The minimum is `√2`, attained for example by the unit square `[0, 1]²` and the right
triangle with vertices `(0, 0)`, `(√2, 0)`, and `(0, √2)`.

Source: https://mathoverflow.net/questions/357041
-/
theorem main :
    IsLeast
      { r : ℝ | ∃ (p u v a b c : ℝ × ℝ),
        MeasureTheory.volume (parallelogram p u v) = 1 ∧
        MeasureTheory.volume (triangle a b c) = 1 ∧
        r = (MeasureTheory.volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal }
      (Real.sqrt 2) := by
  sorry

end OMA.S_mo_357041
