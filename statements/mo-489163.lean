import Mathlib

/-! Source: https://mathoverflow.net/questions/489163 -/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_489163

/-- A restriction on the positive coefficients in the two-variable
distributional identity. If their sum is at most one, equality of laws
forces equality of the samples almost surely, and if it is strictly
less than one, the common sample is zero. No moment bound is needed. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (a b : ℝ),
    0 < a → 0 < b →
    (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) →
    IdentDistrib (fun ω => max (X ω) (Y ω)) (fun ω => a * X ω + b * Y ω) μ μ →
    a + b ≤ 1 → (X =ᵐ[μ] Y) ∧ (a + b < 1 → X =ᵐ[μ] 0) := by sorry

end OMA.S_mo_489163
