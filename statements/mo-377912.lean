import Mathlib
/-! # Radon-Nikodým-like theorem for Radon measures
https://mathoverflow.net/questions/377912 -/
namespace OMA.S_mo_377912
open MeasureTheory
theorem main : ∀ (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.InnerRegular μ] [SigmaFinite μ] (ν : SignedMeasure E)
    [Measure.InnerRegular ν.totalVariation], ν.toJordanDecomposition.posPart ≪ μ →
    ν.toJordanDecomposition.negPart ≪ μ → ∃ f : E → ℝ, LocallyIntegrable f μ ∧
      ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
        (∫ x, g x ∂ν.toJordanDecomposition.posPart) - (∫ x, g x ∂ν.toJordanDecomposition.negPart) =
        ∫ x, f x * g x ∂μ := by sorry
end OMA.S_mo_377912
