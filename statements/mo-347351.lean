import Mathlib

open MeasureTheory

namespace OMA.S_mo_347351

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1

noncomputable def energy (f : ℝ → ℝ) (μ : Measure Sphere) : ℝ :=
  ∫ x : Sphere, (∫ y : Sphere, f (inner ℝ x.val y.val) ∂μ) ∂μ

/-- MathOverflow 347351. With nonnegative derivatives through order m on
the open interval and negative derivative of next order, must every
energy-minimizing probability measure on the two-sphere have finite support? -/
theorem main :
    ∀ (m : ℕ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc (-1) 1) →
      (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (-1) 1)) →
      (∀ k ≤ m, ∀ t ∈ Set.Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
      (∀ t ∈ Set.Ioo (-1) 1, iteratedDeriv (m + 1) f t < 0) →
      ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
        (∀ ν : Measure Sphere, IsProbabilityMeasure ν → energy f μ ≤ energy f ν) →
        ∃ s : Finset Sphere, μ ((s : Set Sphere)ᶜ) = 0 := by
  sorry

end OMA.S_mo_347351
