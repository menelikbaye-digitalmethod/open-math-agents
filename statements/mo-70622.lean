import Mathlib

/-!
# A question about Jung's theorem

MathOverflow 70622 asks whether there is an analogue of Jung's theorem for a
finite set of points on the 2-dimensional sphere in 3-dimensional Euclidean space.

Formalized here is the sharp spherical Jung theorem on the unit sphere S^2 in
R^3: any finite nonempty subset S of S^2 whose pairwise geodesic distances
arccos <x, y> are at most d < arccos (-1 / 3) (equivalently cos d > -1 / 3)
is contained in a unique smallest closed spherical cap of geodesic radius
R in [0, pi / 2), and sin R <= (2 / sqrt 3) * sin (d / 2) (equivalently
cos^2 R >= (1 + 2 * cos d) / 3). The bound d < arccos (-1 / 3) is sharp:
a regular tetrahedron on S^2 has pairwise distance arccos (-1 / 3) and is
not contained in any closed hemisphere.

Source: https://mathoverflow.net/questions/70622
-/

namespace OMA.S_mo_70622

theorem main :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))), S.Nonempty →
      (∀ x ∈ S, ‖x‖ = 1) →
      ∀ d : ℝ, 0 ≤ d → d < Real.arccos (-1 / 3) →
      (∀ x ∈ S, ∀ y ∈ S, Real.arccos (inner ℝ x y) ≤ d) →
      ∃ u : EuclideanSpace ℝ (Fin 3), ∃ R : ℝ,
        ‖u‖ = 1 ∧ 0 ≤ R ∧ R < Real.pi / 2 ∧
        (∀ x ∈ S, Real.arccos (inner ℝ u x) ≤ R) ∧
        Real.sin R ≤ (2 / Real.sqrt 3) * Real.sin (d / 2) ∧
        (∀ u' : EuclideanSpace ℝ (Fin 3), ∀ R' : ℝ,
          ‖u'‖ = 1 → 0 ≤ R' → (∀ x ∈ S, Real.arccos (inner ℝ u' x) ≤ R') →
          R ≤ R' ∧ (R' = R → u' = u)) := by
  sorry

end OMA.S_mo_70622
