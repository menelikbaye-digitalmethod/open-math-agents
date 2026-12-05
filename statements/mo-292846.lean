import Mathlib

/-!
# Continuity of the conditional expectation

Source: https://mathoverflow.net/questions/292846
Credit: @marcusbuffett
-/

namespace OMA.S_mo_292846

open scoped BigOperators

open MeasureTheory ProbabilityTheory

/-- A continuous version exists when the conditional laws admit densities
continuous in the conditioning variable with a common integrable first-moment
bound. No finite-dimensionality assumption is needed. -/
theorem main : ∀ (Ω E F : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (Y : Ω → F)
    (ν : Measure E) (p : F → E → NNReal) (b : E → ℝ),
    Measurable Y → Integrable X μ →
    (∀ y, Measurable (p y)) →
    (∀ᵐ y ∂μ.map Y, condDistrib X Y μ y = ν.withDensity (fun x => p y x)) →
    (∀ᵐ x ∂ν, Continuous fun y => (p y x : ℝ)) →
    (∀ y, ∀ᵐ x ∂ν, (p y x : ℝ) * ‖x‖ ≤ b x) →
    Integrable b ν →
    ∃ g : F → E, Continuous g ∧ (g ∘ Y) =ᵐ[μ] μ[X | (inferInstance : MeasurableSpace F).comap Y] := by
  sorry

end OMA.S_mo_292846
