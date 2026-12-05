import Mathlib

/-!
# Characterizing a convex polygon from the polar coordinates of its vertices

Source: https://mathoverflow.net/questions/278171
Credit: @harryxo

Given radii and angles about a proposed interior point, when are the corresponding
points precisely the vertices of a convex polygon? The criterion is that no point
is a convex combination of the other points and that all four corners of some
positive-sized square centered at the origin are convex combinations of the points.

Formalization notes:
* The reference point is the origin by translation. A polar pair `(r, θ)` is
  represented as the Cartesian pair `(r * cos θ, r * sin θ)`. Radii are nonnegative.
* `ConvexIndependent` expresses that the given points are distinct and each is
  a vertex of their convex hull. The interior condition requires the origin to
  lie in the planar interior, as in the question.
* A convex combination is specified by nonnegative weights summing to one, with
  weights zero off the permitted set of indices. Equality of the sum in the plane
  gives the two scalar equations in the polar coordinates.
-/

open Set

namespace OMA.S_mo_278171

noncomputable def polarPoint (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)

def HasConvexWeights {n : ℕ} (p : Fin n → ℝ × ℝ) (s : Set (Fin n))
    (q : ℝ × ℝ) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧
    (∑ i, w i) = 1 ∧ (∑ i, w i • p i) = q

theorem main : ∀ (n : ℕ) (r : Fin n → NNReal) (θ : Fin n → ℝ),
    let p := fun i => polarPoint (r i) (θ i)
    (ConvexIndependent ℝ p ∧ (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p))) ↔
      (∀ i, ¬ HasConvexWeights p (univ \ {i}) (p i)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
          HasConvexWeights p univ (u, v) := by
  sorry

end OMA.S_mo_278171
