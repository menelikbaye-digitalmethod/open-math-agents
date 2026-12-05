import Mathlib

namespace OMA.S_mo_203553

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem main :
    ∀ {X Y : Type*} (m₀ : MeasurableSpace X) [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (_ : m₀ ≤ mX)
      (K : X → Measure X), Measurable[m₀] K → (∀ x, IsProbabilityMeasure (K x)) →
      (∀ u : X → ℝ, Integrable u μ →
        (fun x => ∫ z, u z ∂K x) =ᵐ[μ] μ[u | m₀]) →
      ∀ f : X × Y → ℝ, Integrable f (μ.prod ν) →
      ∃ g : X × Y → ℝ, StronglyMeasurable[m₀.prod mY] g ∧
        (StronglyMeasurable f → ∀ p : X × Y, g p = ∫ z, f (z, p.2) ∂K p.1) ∧
        (∀ᵐ y ∂ν, ∀ᵐ x ∂μ, g (x, y) = ∫ z, f (z, y) ∂K x) ∧
        g =ᵐ[μ.prod ν] (μ.prod ν)[f | m₀.prod mY] := by
  sorry

end OMA.S_mo_203553
