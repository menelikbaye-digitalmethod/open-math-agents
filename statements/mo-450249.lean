import Mathlib

/-!
# More on shadows of 3D convex bodies

Source: https://mathoverflow.net/questions/450249
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The shadow of a convex body `C` in `ℝ³` is its orthogonal projection onto a plane. The source lets
`C` rotate freely above the plane, so every direction of projection occurs. It asks whether two
claims are easy to prove or to refute:
1. if all shadows of `C` have equal area, then `C` is a sphere;
2. if all shadows of `C` have equal perimeter, then `C` is a sphere.
`main` states claim 2 in its affirmative form: a convex body all of whose shadows have the same
perimeter is a ball. Claim 1 (equal areas) is not part of `main`.

What is known: the question's own note says the comments answered it. By a theorem of Minkowski
(Hilbert and Cohn-Vossen, *Geometry and the Imagination*), the convex bodies of constant girth,
those whose shadows all have the same perimeter, are exactly the bodies of constant width, and
these include bodies other than balls. Claim 1 fails too, by Blaschke's bodies of constant
brightness.

Conventions.
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)`. A convex body is a compact convex set with nonempty interior.
* The shadow along a unit vector `u` is the image of `K` under the orthogonal projection
  `x ↦ x - ⟪x, u⟫ u` onto the plane `u⊥` through the origin. Projecting onto another plane with
  normal `u` gives a translate of this shadow, with the same perimeter, so the planes through the
  origin give every shadow up to translation.
* The perimeter of a shadow is the one-dimensional Hausdorff measure of its intrinsic frontier,
  the boundary of the shadow relative to its affine span. For a convex body the affine span of
  every shadow is its whole plane, so this is the boundary curve of the shadow inside the plane.
  `μH[1]` is length on curves. Perimeters are values in `ℝ≥0∞`, and equal perimeters means one
  value `c` that every shadow's perimeter equals.
* "`C` is a sphere" means that `C` is a closed ball `closedBall x r`, since `C` is a solid body.
  For a convex body this is the same as its boundary being a round sphere.
-/

namespace OMA.S_mo_450249

open MeasureTheory
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The shadow along the unit vector `u`: orthogonal projection onto the plane `u⊥`. -/
def shadow (K : Set Space) (u : Space) : Set Space :=
  (fun x : Space => x - (inner ℝ x u) • u) '' K

/-- The perimeter of the shadow: `μH[1]` of its boundary relative to its affine span. -/
noncomputable def shadowPerimeter (K : Set Space) (u : Space) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (shadow K u))

/-- Claim 2: a convex body whose shadows all have the same perimeter is a ball. -/
theorem main :
    ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∃ c : ℝ≥0∞, ∀ u : Space, ‖u‖ = 1 → shadowPerimeter K u = c) →
      ∃ (x : Space) (r : ℝ), K = Metric.closedBall x r := by
  sorry

end OMA.S_mo_450249
