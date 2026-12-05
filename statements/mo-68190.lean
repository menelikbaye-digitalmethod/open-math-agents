import Mathlib

/-!
# BM and interpretation of stopping time sigma algebra

Source: https://mathoverflow.net/questions/68190
Credit: @jaredwilder

READING CHOICES:
- The question asks for an interpretation of the expectation involving an arbitrary event and the survival event, conditional on the stopped sigma algebra.
- The answer is the integral of the product of the two conditional event probabilities, and equivalently the expectation with the two events exchanged.
- We express the answer in the more general setting of an arbitrary probability space, two measurable events and any sub-sigma algebra. Instantiate the latter with the stopped Brownian filtration and the second event with survival until the specified time. No independence or measurability of the first event in the smaller sigma algebra is assumed.
- Event probabilities conditional on the sigma algebra are the real conditional expectations of indicator functions.
-/

open MeasureTheory

namespace OMA.S_mo_68190

universe u

noncomputable def eventIndicator {Ω : Type u} (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

/-- The interpretation of the mixed expectation, valid for every event and every stopped information sigma algebra. -/
theorem main : ∀ (Ω : Type u) [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ m₀ →
    ∀ A E : Set Ω, MeasurableSet[m₀] A → MeasurableSet[m₀] E →
    ((∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ) =
      (∫ x, (μ[eventIndicator E | m]) x * (μ[eventIndicator A | m]) x ∂μ)) ∧
    ((∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ) =
      (∫ x, eventIndicator A x * (μ[eventIndicator E | m]) x ∂μ)) := by
  sorry

end OMA.S_mo_68190
