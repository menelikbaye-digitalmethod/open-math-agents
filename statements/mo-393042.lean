import Mathlib

/-!
# Closure of finite support measures in the Wasserstein metric

Source: https://mathoverflow.net/questions/393042
Credit: @marcusbuffett
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace OMA.S_mo_393042

/-- In an arbitrary metric space, a probability measure of finite first
moment is in the 1-Wasserstein closure of the finitely supported probability
measures exactly when it is concentrated on a closed separable subspace.
Arbitrarily small Wasserstein distance is expressed through transport plans
of arbitrarily small cost. -/
theorem main :
    ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ],
      ((∫⁻ x, edist x x₀ ∂μ) < ∞) →
      ((∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
          (∫⁻ p, edist p.1 p.2 ∂π) < ε) ↔
      ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S)) := by
  sorry

end OMA.S_mo_393042
