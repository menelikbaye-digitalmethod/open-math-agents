import Mathlib

/-!
# Mean and median of fish lifetimes

MathOverflow 154517, https://mathoverflow.net/questions/154517.

This formalizes the first question about whether a summary of the lifetime
law determines population dynamics. For an initially empty pond with
homogeneous Poisson immigration of rate λ and independent lifetimes of
law μ, the expected population at time t is λ times the expectation of
min(z, t). The claim tests whether the mean and a shared unique median determine
even this expected trajectory.
-/

namespace OMA.S_mo_154517

open MeasureTheory

def IsMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
  ENNReal.ofReal (1 / 2) ≤ μ (Set.Iic m) ∧
    ENNReal.ofReal (1 / 2) ≤ μ (Set.Ici m)

noncomputable def expectedPopulation (rate t : ℝ) (μ : Measure ℝ) : ℝ :=
  rate * ∫ z, min z t ∂μ

theorem main :
    ∀ (rate : ℝ), 0 < rate →
      ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∀ᵐ z ∂μ, 0 ≤ z) → (∀ᵐ z ∂ν, 0 ≤ z) →
      Integrable id μ → Integrable id ν →
      (∫ z, z ∂μ) = (∫ z, z ∂ν) →
      (∃ m, (∀ r, IsMedian μ r ↔ r = m) ∧ (∀ r, IsMedian ν r ↔ r = m)) →
      ∀ t : ℝ, 0 ≤ t → expectedPopulation rate t μ = expectedPopulation rate t ν := by
  sorry

end OMA.S_mo_154517
