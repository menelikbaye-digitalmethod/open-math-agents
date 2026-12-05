import Mathlib

/-!
An invariant probability measure gives the iterated integral identity for every
real Lᵠ function with 1 ≤ q < ∞. The inner integral exists at almost every starting point.

Source: https://mathoverflow.net/questions/154090
-/

namespace OMA.S_mo_154090

open MeasureTheory ProbabilityTheory
open scoped ENNReal


theorem main : ∀ (E : Type) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (p : Kernel E E) [IsMarkovKernel p],
    p ∘ₘ μ = μ → ∀ (q : ℝ≥0∞), 1 ≤ q → q < ⊤ → ∀ f : E → ℝ, MemLp f q μ →
    (∀ᵐ x ∂μ, Integrable f (p x)) ∧
      (∫ x, ∫ y, f y ∂p x ∂μ) = ∫ x, f x ∂μ := by sorry

end OMA.S_mo_154090
