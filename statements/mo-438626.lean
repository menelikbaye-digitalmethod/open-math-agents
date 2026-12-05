import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The closest ellipse to a given triangle

Source: https://mathoverflow.net/questions/438626
Credit: @yhay81

The question asks for the ellipse closest to a given triangle in the Hausdorff distance. A
comment suggests the easier problem of the radius that minimizes this distance among circles
centred at the incenter, and a second comment answers it: "For circles around the incenter, I
think the optimal radius is `½(1 + cot(α/2))` times the inradius, where `α` is the smallest
angle in the triangle."

Stated here: that answer for the equilateral triangle, where it says that the radius
`ρ₀ = ½(1 + cot(π/6))` (here `α = π/3`, inradius `1`) is optimal. The triangle `T` is the
closed (filled) triangle in the Euclidean plane with incenter `0`, inradius `1` and vertices
`(0, 2)`, `(±√3, -1)`, given by its three side inequalities, and the circle of radius `ρ`
around the incenter is the closed disk `closedBall 0 ρ`. The claim is that no radius `ρ ≥ 0`
gives a smaller Hausdorff distance between `T` and the disk than `ρ₀` does. Since the comment
is made for every triangle, this is a special case of it.

Not stated here: the question about ellipses, the comment's claim for other triangles, and
Note 3 of the question.
-/

namespace OMA.S_mo_438626

/-- The closed equilateral triangle with incenter `0`, inradius `1` and vertices `(0, 2)`,
`(√3, -1)` and `(-√3, -1)`. -/
def T : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -1 ≤ p 1 ∧ Real.sqrt 3 * p 0 + p 1 ≤ 2 ∧ -(Real.sqrt 3 * p 0) + p 1 ≤ 2}

/-- The comment's radius: `½(1 + cot(α/2))` times the inradius `1`, with `α = π/3`. -/
noncomputable def ρ₀ : ℝ := 1 / 2 * (1 + Real.cot (Real.pi / 3 / 2)) * 1

/-- The comment's radius minimizes the Hausdorff distance from `T` among the disks around the
incenter. -/
theorem main :
    ∀ ρ : ℝ, 0 ≤ ρ →
      Metric.hausdorffDist T (Metric.closedBall 0 ρ₀) ≤
        Metric.hausdorffDist T (Metric.closedBall 0 ρ) := by
  sorry

end OMA.S_mo_438626
