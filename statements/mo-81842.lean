import Mathlib

open MeasureTheory

namespace OMA.S_mo_81842

/-- https://mathoverflow.net/questions/81842
If an occupation time lies between 0 and t and a weight is nonnegative, its
exponential damping is between e^(−t) and 1 times the undamped integral.
This is the conditional Feynman–Kac bound for the displayed heat equation;
the representation and Brownian occupation time are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : ℝ) (a w : Ω → ℝ), 0 ≤ t →
    (∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ t ∧ 0 ≤ w x) →
    Integrable w μ → Integrable (fun x => Real.exp (-a x) * w x) μ →
    Real.exp (-t) * (∫ x, w x ∂μ) ≤ ∫ x, Real.exp (-a x) * w x ∂μ ∧
    (∫ x, Real.exp (-a x) * w x ∂μ) ≤ ∫ x, w x ∂μ := by
  sorry

end OMA.S_mo_81842