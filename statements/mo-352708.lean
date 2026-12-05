import Mathlib

open CompactlySupported MeasureTheory

namespace OMA.S_mo_352708

/-- On a locally compact Hausdorff space with its Borel sigma algebra,
regularity characterizes the measures induced by positive linear
functionals on the compactly supported continuous functions. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X),
    μ.Regular ↔ ∃! Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, RealRMK.rieszMeasure Λ = μ := by
  sorry

end OMA.S_mo_352708
