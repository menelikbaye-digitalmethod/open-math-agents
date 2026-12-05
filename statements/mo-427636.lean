import Mathlib

/-!
# Prescribed expectations of dyadic Bernoulli subseries

Source: https://mathoverflow.net/questions/427636
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_427636

noncomputable def weightedBernoulli {Ω : Type*} (A : ℤ → Set Ω) (k : ℤ) (ω : Ω) : ℝ≥0∞ :=
  (A k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ k)) ω

/-- The known total expectation is a premise. The events need not be independent
for the expectation of a subseries to depend only on their probabilities. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (A : ℤ → Set Ω) (a b : ℝ), 0 < a → a < b →
        (∀ k, MeasurableSet (A k)) →
        (∀ k, μ (A k) = ENNReal.ofReal (1 / (1 + Real.exp (a * (2 : ℝ) ^ k)))) →
        (∫⁻ ω, ∑' k : ℤ, weightedBernoulli A k ω ∂μ) = ENNReal.ofReal (1 / a) →
        ∃ I : Set ℤ, (∫⁻ ω, ∑' k : I, weightedBernoulli A k ω ∂μ) = ENNReal.ofReal (1 / b) := by
  sorry

end OMA.S_mo_427636
