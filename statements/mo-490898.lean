import Mathlib

namespace OMA.S_mo_490898

open MeasureTheory

/-- MathOverflow 490898 asks whether a measurable family of diffuse Borel probability
measures on the real line can have the following property. For each Borel set of positive
average mass, the indices assigning it full mass have positive Lebesgue measure.
Diffuseness on the real line means that every singleton has measure zero. -/
theorem main :
    ∃ μ : unitInterval → Measure ℝ,
      (∀ x, IsProbabilityMeasure (μ x)) ∧ (∀ x, NullSingletonClass (μ x)) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun x => μ x A) ∧
        (0 < ∫⁻ x, μ x A → 0 < volume {x | μ x A = 1}) := by
  sorry

end OMA.S_mo_490898
