import Mathlib

/-!
# Convex planar regions such that every boundary point has a 'fair bisector' passing thru it

Source: https://mathoverflow.net/questions/473352
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A fair bisector of a planar convex region is a line that cuts the region into two convex pieces of
equal area and equal perimeter. If the region is centrally symmetric, the line through any
boundary point and the centre is a fair bisector. The source asks for the converse: if a planar
convex region has a fair bisector through every one of its boundary points, must it be centrally
symmetric? `main` states the affirmative answer: every such region is centrally symmetric.

Conventions.
* A planar convex region is a convex body `K` in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): compact,
  convex, with nonempty interior. Its boundary points are the points of `frontier K`.
* A line is given by a point `x` on it and a nonzero normal vector `n`. It cuts `K` into the two
  closed pieces `K ∩ {y | 0 ≤ ⟪y - x, n⟫}` and `K ∩ {y | ⟪y - x, n⟫ ≤ 0}` (the second is written
  with the normal `-n`). Both pieces are convex. A line through `x` that misses the interior of
  `K` leaves one piece of area `0` and the other of area `area K > 0`, so the equal-area condition
  already forces the line to cut `K` into two pieces with nonempty interior; no further condition
  on the line is imposed, as in the source.
* Area is Lebesgue measure `volume`. The perimeter of a piece is the one-dimensional Hausdorff
  measure `μH[1]` of its frontier (for a planar convex body this is its usual perimeter). Both
  are compared as values in `ℝ≥0∞`. The cut segment lies on the boundary of both pieces, so equal
  perimeters is the same as the line halving the boundary length of `K`.
* Centrally symmetric means: there is a centre `c` with `2 • c - y ∈ K` for every `y ∈ K`.
-/

namespace OMA.S_mo_473352

open MeasureTheory
open scoped RealInnerProductSpace

/-- The closed half-plane of points `y` with `⟪y - x, n⟫ ≥ 0`, bounded by the line through `x`
with normal `n`. -/
def halfPlane (x n : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ ⟪y - x, n⟫}

/-- The line through `x` with normal `n ≠ 0` is a fair bisector of `K`: the two pieces it cuts
`K` into have equal area and equal perimeter. -/
def IsFairBisector (K : Set (EuclideanSpace ℝ (Fin 2))) (x n : EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  n ≠ 0 ∧ volume (K ∩ halfPlane x n) = volume (K ∩ halfPlane x (-n)) ∧
    μH[1] (frontier (K ∩ halfPlane x n)) = μH[1] (frontier (K ∩ halfPlane x (-n)))

/-- `K` is centrally symmetric. -/
def IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin 2), ∀ y ∈ K, (2 : ℝ) • c - y ∈ K

/-- A planar convex body with a fair bisector through every boundary point is centrally
symmetric. -/
theorem main :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ x ∈ frontier K, ∃ n : EuclideanSpace ℝ (Fin 2), IsFairBisector K x n) →
      IsCentrallySymmetric K := by
  sorry

end OMA.S_mo_473352
