import Mathlib

/-!
# A distance-to-boundary bound for the Riesz boundary potential
Source: https://mathoverflow.net/questions/407674

With δ the distance to the boundary, the potential is at most the
surface area divided by δ^(n-1). The bound holds for any finite measure
on the boundary, in particular the surface measure of a smooth bounded
domain in Euclidean space. This formulation uses the two properties
needed for the estimate: finite boundary measure and positive distance.
-/

open MeasureTheory

namespace OMA.S_mo_407674

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure (σ.restrict (frontier Ω))]
      (x : EuclideanSpace ℝ (Fin n)),
      0 < Metric.infDist x (frontier Ω) →
      (∫ z in frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ∂σ) ≤
        σ.real (frontier Ω) / Metric.infDist x (frontier Ω) ^ (n - 1) := by
  sorry

end OMA.S_mo_407674
