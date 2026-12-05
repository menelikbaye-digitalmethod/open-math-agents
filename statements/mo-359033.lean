import Mathlib

/-! Source: https://mathoverflow.net/questions/359033 -/

namespace OMA.S_mo_359033

open MeasureTheory
open scoped ENNReal

def IsCoupling {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- A bounded continuous cost reconstructed from an observed transport plan makes precisely the couplings supported there optimal. -/
theorem main : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)),
    [IsProbabilityMeasure π] → IsCoupling μ ν π →
    ∃ c : X × Y → ℝ≥0∞,
      Continuous c ∧ (∀ z, c z ≤ 1) ∧
      (∀ z, c z = 0 ↔ z ∈ π.support) ∧
      ∀ γ : Measure (X × Y), IsCoupling μ ν γ →
        ((∫⁻ z, c z ∂π) ≤ (∫⁻ z, c z ∂γ)) ∧
        ((∫⁻ z, c z ∂γ) = (∫⁻ z, c z ∂π) ↔ γ π.supportᶜ = 0) := by sorry

end OMA.S_mo_359033
