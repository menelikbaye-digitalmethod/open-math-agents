import Mathlib

/-!
# Asymmetry of projections

Source: https://mathoverflow.net/questions/390499

The author asks whether a convex body with the same asymmetry ratio in every hyperplane
projection must be centrally symmetric. The dimension range follows the reformulation in
the edited question, which considers general convex bodies in dimensions greater than two.
-/

namespace OMA.S_mo_390499

open MeasureTheory
open scoped Pointwise

/-- The asymmetry ratio of the projection of `K` onto a linear hyperplane `H`.
The common normalization factor of hyperplane volume cancels in the ratio. -/
noncomputable def projectionAsymmetry {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let P := H.starProjection '' K
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure ((n : ℝ) - 1)
  (μ (P - P)).toReal / (2 ^ (n - 1) * (μ P).toReal)

theorem main : ∀ n : ℕ, 2 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ U = n - 1 → Module.finrank ℝ V = n - 1 →
        projectionAsymmetry K U = projectionAsymmetry K V) →
    ∃ c : EuclideanSpace ℝ (Fin n), ∀ x, x ∈ K ↔ c + (c - x) ∈ K := by
  sorry

end OMA.S_mo_390499

