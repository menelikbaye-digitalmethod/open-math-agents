import Mathlib

/-!
# Convex order of two pushforwards

Source: https://mathoverflow.net/questions/430088
-/

open MeasureTheory Set

namespace OMA.S_mo_430088

/-- If one vector field is a weighted average of measure-preserving
rearrangements of the other, the pushforwards are in convex order, in
the sense of their integrals against convex functions with finite integrals. -/
theorem main :
    ∀ {d n : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
      (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (τ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (w : Fin n → ℝ),
      IsProbabilityMeasure ρ → ρ ≪ volume →
      Measurable F → Measurable G → Integrable G ρ →
      (∀ i, MeasurePreserving (τ i) ρ ρ) →
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ᵐ x ∂ρ, F x = ∑ i, w i • G (τ i x)) →
      Integrable F ρ ∧
      ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ univ h →
        Integrable h (ρ.map G) → Integrable h (ρ.map F) ∧
        (∫ y, h y ∂ρ.map F) ≤ ∫ y, h y ∂ρ.map G := by
  sorry

end OMA.S_mo_430088
