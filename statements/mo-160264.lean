import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_160264

def observed (ω : Bool) : Finset Bool :=
  if ω then Finset.univ else {false}

def payoff (ω : Bool) : ℝ := if ω then 1 else 0

noncomputable def expectation (g : Bool → ℝ) : ℝ := (g false + g true)/2

noncomputable def membershipMean (x : Bool) : ℝ :=
  expectation (fun ω ↦ if x ∈ observed ω then payoff ω else 0) /
    expectation (fun ω ↦ if x ∈ observed ω then 1 else 0)

noncomputable def hit (A : Set Bool) : ℝ := by
  classical
  exact expectation (fun ω ↦ if ∃ x ∈ observed ω, x ∈ A then 1 else 0)

noncomputable def choquet (g : Bool → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), hit {x | t < g x}

theorem main :
    (expectation payoff = 1/2 ∧ membershipMean false = 1/2 ∧ membershipMean true = 1 ∧
      choquet membershipMean = 3/4 ∧
      ¬ ∃ g : Bool → ℝ, (∀ x, g x = membershipMean x) ∧ choquet g = expectation payoff) ∧
    (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (Z : Ω → E),
      Integrable Y μ → Measurable Z →
      ∃ g : E → ℝ, Measurable g ∧ Integrable g (Measure.map Z μ) ∧
        (fun ω ↦ g (Z ω)) = μ[Y | mE.comap Z] ∧
        (∀ A : Set E, MeasurableSet A →
          (∫ x in A, g x ∂(Measure.map Z μ)) = ∫ ω in Z ⁻¹' A, Y ω ∂μ) ∧
        (∫ x, g x ∂(Measure.map Z μ)) = ∫ ω, Y ω ∂μ) := by
  sorry

end OMA.S_mo_160264

