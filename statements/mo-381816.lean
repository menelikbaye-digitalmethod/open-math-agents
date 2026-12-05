import Mathlib

open Set MeasureTheory ProbabilityTheory TopologicalSpace

namespace OMA.S_mo_381816

/-- A proper subset of a metrizable space admits a regular probability measure
that assigns it zero mass. Without a Baire hypothesis, a locally convex
metrizable space may itself be meagre. Even on the real line, a closed meagre
set can have positive standard Gaussian measure. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
      (A : Set X), A ≠ univ →
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ A = 0) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : MetrizableSpace X)
      (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X) (_ : LocallyConvexSpace ℝ X)
      (_ : MeasurableSpace X) (_ : BorelSpace X),
      IsMeagre (univ : Set X) ∧
        ¬ (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ univ = 0)) ∧
    (∃ A : Set ℝ, IsClosed A ∧ IsMeagre A ∧ 0 < gaussianReal 0 1 A) := by
  sorry

end OMA.S_mo_381816
