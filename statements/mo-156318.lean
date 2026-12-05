import Mathlib

/-!
# MathOverflow 156318

Source: https://mathoverflow.net/questions/156318

Let `X` be a complete Hausdorff topological vector space over `ℝ` whose
continuous dual separates points, and let `k : X* → X` be a continuous
linear covariance operator (symmetric and nonnegative-definite) whose
range is separable. Must there exist a probability measure on `X` having
`k` as its covariance operator?
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_156318

/-- A continuous linear map `k : X* → X` is a covariance operator if it is
symmetric and nonnegative-definite. -/
def IsCovarianceOperator {X : Type}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    (k : StrongDual ℝ X →L[ℝ] X) : Prop :=
  (∀ φ ψ : StrongDual ℝ X, ψ (k φ) = φ (k ψ)) ∧
  (∀ φ : StrongDual ℝ X, 0 ≤ φ (k φ))

/-- The measure `P` has covariance operator `k`. -/
def HasCovariance {X : Type}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    [MeasurableSpace X]
    (P : Measure X) (k : StrongDual ℝ X →L[ℝ] X) : Prop :=
  (∀ φ : StrongDual ℝ X, Integrable (fun x => φ x) P) ∧
  (∀ φ ψ : StrongDual ℝ X,
    Integrable (fun x => (φ x - ∫ y, φ y ∂P) * (ψ x - ∫ y, ψ y ∂P)) P) ∧
  (∀ φ ψ : StrongDual ℝ X,
    ψ (k φ) = ∫ x, (φ x - ∫ y, φ y ∂P) * (ψ x - ∫ y, ψ y ∂P) ∂P)

theorem main :
    ∀ (X : Type)
      [AddCommGroup X] [Module ℝ X]
      [UniformSpace X] [IsUniformAddGroup X] [CompleteSpace X] [T2Space X]
      [ContinuousSMul ℝ X] [SeparatingDual ℝ X]
      [MeasurableSpace X] [BorelSpace X]
      (k : StrongDual ℝ X →L[ℝ] X),
      IsCovarianceOperator k →
      TopologicalSpace.SeparableSpace
        (LinearMap.range (k : StrongDual ℝ X →ₗ[ℝ] X)) →
      ∃ (P : Measure X), IsProbabilityMeasure P ∧ HasCovariance P k := by
  sorry

end OMA.S_mo_156318
