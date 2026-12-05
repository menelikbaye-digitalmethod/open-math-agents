import Mathlib

/-!
# Equiareal shapes in $\mathbb{R}^d$

Source: https://mathoverflow.net/questions/151087
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A point `p` of a closed curve in the plane is equichordal when every chord through `p` has the
same length. The source extends this to `ℝ^d`: a closed, solid shape `S ⊂ ℝ^d` is equiareal when
some point `p ∈ S` has the property that every `(d−1)`-plane through `p` meets `S` in a set of the
same `(d−1)`-volume. In `ℝ³` these are the plane sections and their areas. The source first asks
whether a shape can have more than one equiareal point. In an addition (7 Dec 2013) it says that
the first order of business is to decide whether there is any equiareal shape that is not a sphere,
and asks whether the equiareal property characterizes spheres.

`main` answers that question in the affirmative form: there is an equiareal shape in `ℝ³` that is
not a ball. It asks for more than the source does, since the shape must be a convex body. A
witness to `main` also shows that the equiareal property does not characterize balls.

Not stated: the question about two or more equiareal points, and dimensions other than three.
The source works in `ℝ³` (its sketches and its own failed construction are there), and one
example in one dimension settles whether any non-spherical equiareal shape exists. In `ℝ²` the
sections are chords and the property is equichordality, where non-circular examples are classical.

Conventions.
* Space: `EuclideanSpace ℝ (Fin 3)`.
* A closed, solid shape is taken to be a convex body: compact, convex, with nonempty interior.
  Such a set is closed and is the closure of its interior. Requiring convexity strengthens an
  existence claim. It is natural here because the equichordal problem concerns convex curves.
* A plane through `p` is an affine subspace containing `p` whose direction has dimension `2`.
* Area is `μHE[2]`, the 2-dimensional Hausdorff measure normalized to agree with Lebesgue measure
  on planes. Any other positive multiple of `μH[2]` gives the same notion, since only equality of
  the section areas matters.
* A sphere, for a solid shape, is a closed round ball `Metric.closedBall c r`. `main` excludes
  every centre `c` and every real radius `r`.
* The equiareal point must lie in `S`, as in the source.
-/

namespace OMA.S_mo_151087

open MeasureTheory
open scoped ENNReal

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `p` is an equiareal point of `S`: `p ∈ S`, and all plane sections of `S` through `p` have the
same area. -/
def IsEquiarealPoint (S : Set E3) (p : E3) : Prop :=
  p ∈ S ∧ ∃ A : ℝ≥0∞, ∀ P : AffineSubspace ℝ E3, p ∈ P → Module.finrank ℝ P.direction = 2 →
    μHE[2] (S ∩ (P : Set E3)) = A

/-- There is a convex body in `ℝ³` with an equiareal point that is not a ball. -/
theorem main :
    ∃ S : Set E3, IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
      (∃ p : E3, IsEquiarealPoint S p) ∧ ∀ (c : E3) (r : ℝ), S ≠ Metric.closedBall c r := by
  sorry

end OMA.S_mo_151087
