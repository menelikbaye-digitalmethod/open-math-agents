import Mathlib

/-!
# Bounding the length difference of two curves given the Fréchet distance between them

Source: https://mathoverflow.net/questions/398178

Question (Peter Li, MathOverflow 398178, 2021; CC BY-SA 4.0). Given two simple, closed, convex,
planar curves `C₁` and `C₂`, let their lengths be `ℓ₁` and `ℓ₂`, respectively, and their Fréchet
distance be `d_f`. Prove that `|ℓ₁ - ℓ₂| ≤ 2 * π * d_f`.

As noted in the question, for closed convex planar curves the Fréchet distance coincides with the
Hausdorff distance between the curves (and equivalently between the compact convex bodies they
enclose). The perimeter of a planar convex body `K : ConvexBody (EuclideanSpace ℝ (Fin 2))` is
defined geometrically as the supremum of Euclidean edge-length sums of convex polygons inscribed
in `K`.

Translation choices:
* `Plane` is `EuclideanSpace ℝ (Fin 2)`.
* A convex polygon `v : Fin (n + 1) → Plane` is characterized via monotone outward-normal angles
  `θ : Fin (n + 1) → ℝ` spanning at most `2 * π`, with edges directed along `θ i + π / 2` and all
  vertices lying in the corresponding closed half-planes.
* `convexPerim K` is the supremum of `polyPerim v` over all convex polygons inscribed in `K`
  (this equals the boundary arc length when `K` has nonempty interior, and twice the segment
  length on a line segment).
* Hausdorff distance at most `d ≥ 0` between `K₁` and `K₂` is expressed symmetrically by
  `↑K₁ ⊆ ↑K₂ + Metric.closedBall 0 d` and `↑K₂ ⊆ ↑K₁ + Metric.closedBall 0 d`.
-/

namespace OMA.S_mo_398178

open scoped Pointwise

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def unitVec (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

noncomputable def polyPerim {n : ℕ} (v : Fin (n + 1) → Plane) : ℝ :=
  ∑ i : Fin (n + 1), dist (v i) (v (i + 1))

def IsConvexPolygon {n : ℕ} (v : Fin (n + 1) → Plane) : Prop :=
  ∃ θ : Fin (n + 1) → ℝ, Monotone θ ∧ θ (Fin.last n) - θ 0 ≤ 2 * Real.pi ∧
    ∀ i : Fin (n + 1),
      v (i + 1) - v i = dist (v i) (v (i + 1)) • unitVec (θ i + Real.pi / 2) ∧
      ∀ j : Fin (n + 1), inner ℝ (v j - v i) (unitVec (θ i)) ≤ 0

noncomputable def convexPerim (K : Set Plane) : ℝ :=
  sSup { p : ℝ | ∃ (n : ℕ) (v : Fin (n + 1) → Plane),
    IsConvexPolygon v ∧ (∀ i, v i ∈ K) ∧ p = polyPerim v }

/-- For any two compact convex planar bodies within Hausdorff distance `d ≥ 0`, their perimeters
differ by at most `2 * π * d`. -/
theorem main :
    ∀ (K₁ K₂ : ConvexBody Plane) (d : ℝ), 0 ≤ d →
      (K₁ : Set Plane) ⊆ (K₂ : Set Plane) + Metric.closedBall 0 d →
      (K₂ : Set Plane) ⊆ (K₁ : Set Plane) + Metric.closedBall 0 d →
      |convexPerim (K₁ : Set Plane) - convexPerim (K₂ : Set Plane)| ≤ 2 * Real.pi * d := by
  sorry

end OMA.S_mo_398178
