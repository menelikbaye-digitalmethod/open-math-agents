import Mathlib

/-!
# The volume of a shrinking convex hull

Source: https://mathoverflow.net/questions/355755

The hull joins the origin to the ball obtained by scaling both its center
and radius by the reciprocal of r. Its intersection with the unit ball
has volume tending to zero in every positive dimension. This rules out
the proposed eventual positive lower bound.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.S_mo_355755

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (z : EuclideanSpace ℝ (Fin d)) (s : ℝ),
      0 < s → 0 ∉ Metric.ball z s →
      Tendsto
        (fun r : ℝ => volume
          (convexHull ℝ ({0} ∪ Metric.ball (r⁻¹ • z) (s / r)) ∩ Metric.ball 0 1))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
  sorry

end OMA.S_mo_355755
