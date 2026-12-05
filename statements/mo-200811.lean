import Mathlib

open MeasureTheory

namespace OMA.S_mo_200811

/-- https://mathoverflow.net/questions/200811
For any integrable nonnegative integer-valued zero-count Z, Markov's
inequality bounds the upper tail by E[Z]/m. This applies to a random
polynomial whenever Z is its real-zero count and the expectation is known;
it gives a general polynomial tail bound, not the conjectured exponential
one. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℕ) (hZ : Integrable (fun ω => (Z ω : ℝ)) μ) (m : ℝ) (hm : 0 < m),
    μ.real {ω | m ≤ (Z ω : ℝ)} ≤ (∫ ω, (Z ω : ℝ) ∂μ) / m := by
  sorry

end OMA.S_mo_200811
