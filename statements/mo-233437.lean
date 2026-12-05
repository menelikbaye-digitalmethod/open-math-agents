import Mathlib

/-! Source: https://mathoverflow.net/questions/233437 -/

open MeasureTheory Set

namespace OMA.S_mo_233437

noncomputable def logTransform (x : ℝ) : ℝ := Real.log (1 + x)

noncomputable def variance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) : ℝ := (∫ ω, (f ω)^2 ∂μ) - (∫ ω, f ω ∂μ)^2

/-- The conditional probability hypotheses are written after multiplying
by the probability of the conditioning event. The bounds hold for any
joint law with the indicated support, including continuous marginals. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (M k : ℝ),
    0 < M → 0 < k → k < 1 → Measurable X → Measurable Y →
    (∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M ∧ Y ω ∈ Ioc 0 M) →
    (∀ b ∈ Ioc 0 M,
      μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b} ∧
      μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) →
    |(∫ ω, logTransform (Y ω) ∂μ) - (∫ ω, logTransform (X ω) ∂μ)| ≤ k * logTransform M ∧
    |variance μ (logTransform ∘ Y) - variance μ (logTransform ∘ X)| ≤
      3 * k * (logTransform M)^2 := by sorry

end OMA.S_mo_233437
