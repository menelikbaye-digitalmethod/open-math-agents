import Mathlib

/-!
# A direct distance controlled by holomorphic test functions

Ben Deitmar asks for a distance between two empirical measures on [0,1] that
decays faster than logarithmically under a uniform holomorphic test bound.
Here the distance uses their ordinary characteristic functions on the real
line. For sorted lists of n observations the measures are the equally weighted
sums of the n point masses. Integrating a test function is then its sample
average. The statement gives the bound C/n, and applies to all probability
measures supported on the interval. The Wasserstein question in the example
concerns a different metric.

Source: https://mathoverflow.net/questions/496970
-/
namespace OMA.S_mo_496970
open MeasureTheory Complex

/-- Exponentially weighted uniform distance between the characteristic functions. -/
noncomputable def fourierDist (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  ⨆ t : ℝ, ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)

/-- The source's inequality for holomorphic functions on the disk of radius two,
written with an arbitrary uniform bound K in place of the supremum norm. -/
def TestBound (ε : ℝ) (μ ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f (Metric.ball 0 2) →
    (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ K) →
    ‖(∫ x : ℝ, f x ∂(μ : Measure ℝ)) - ∫ x : ℝ, f x ∂(ν : Measure ℝ)‖ ≤ ε * K

theorem main :
    (∀ μ ν, 0 ≤ fourierDist μ ν) ∧
    (∀ μ ν, fourierDist μ ν = 0 ↔ μ = ν) ∧
    (∀ μ ν, fourierDist μ ν = fourierDist ν μ) ∧
    (∀ μ ν ξ, fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ) ∧
    (∀ (n : ℕ) (C : ℝ) (μ ν : ProbabilityMeasure ℝ), 0 < n → 0 ≤ C →
      (μ : Measure ℝ) (Set.Icc 0 1) = 1 → (ν : Measure ℝ) (Set.Icc 0 1) = 1 →
      TestBound (C / n) μ ν → fourierDist μ ν ≤ C / n) := by
  sorry
end OMA.S_mo_496970
