import Mathlib

/-! # Concentration of infinite-dimensional Gaussian measure
Source: https://mathoverflow.net/questions/243567

Finite-dimensional ball probability test. The sequence space carries its usual product topology (the summable-weight interpretation of the metric in the question). -/
namespace OMA.S_mo_243567
open MeasureTheory ProbabilityTheory
abbrev H := ↥(lp (fun _ : ℕ => ℝ) 2)

theorem main : ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] [IsGaussian μ],
    (∀ L : H →L[ℝ] ℝ, ∫ x, L x ∂μ = 0) → ∀ Q : H →L[ℝ] (ℕ → ℝ),
    (μ.map Q) {y | Summable (fun i : ℕ => (y i)^2)} = 1 ↔
    (⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)}) = 1 := by sorry
end OMA.S_mo_243567
