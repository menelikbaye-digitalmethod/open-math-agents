import Mathlib

namespace OMA.S_mo_304469

/-- Source: https://mathoverflow.net/questions/304469
A measurable change of variables preserves the average of a scalar function
when the source measure is the pullback measure. This is the measure-theoretic
identity needed to compare average scalar curvature under a diffeomorphism;
the identification with metric volume and normalized Ricci-flow uniqueness
are not formalized. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] (μ ν : MeasureTheory.Measure X)
    (φ : X ≃ᵐ X), MeasureTheory.MeasurePreserving φ μ ν → ∀ f : X → ℝ,
    (∫ x, f (φ x) ∂μ) / (μ Set.univ).toReal =
      (∫ x, f x ∂ν) / (ν Set.univ).toReal := by
  sorry

end OMA.S_mo_304469