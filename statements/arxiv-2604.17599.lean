import Mathlib

/-!
# Chord distance is strictly shorter than spherical distance

Christina Sormani, *Geometric Stability of the Schoen-Yau Zero Mass Theorem*,
equation (31) in the discussion of Example 2.1.
https://arxiv.org/abs/2604.17599

For distinct points of the standard unit two-sphere, the Euclidean chord is
strictly shorter than a minimizing spherical arc. On the unit sphere the
Riemannian distance is the central angle, in radians.
-/

namespace OMA.S_arxiv_2604_17599

theorem main :
    ∀ p q : EuclideanSpace ℝ (Fin 3),
    ‖p‖ = 1 → ‖q‖ = 1 → p ≠ q → dist p q < InnerProductGeometry.angle p q := by
  sorry

end OMA.S_arxiv_2604_17599
