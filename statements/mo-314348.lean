import Mathlib

/-! Source: https://mathoverflow.net/questions/314348 (uniqueness of boundary representation). -/

namespace OMA.S_mo_314348

open MeasureTheory

def Maximal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (D : Set E) (μ : Measure E) : Prop :=
  (∀ᵐ x ∂μ, x ∈ D) ∧ ∀ (ν : Measure E) [IsFiniteMeasure ν],
    (∀ᵐ x ∂ν, x ∈ D) →
    (∀ f : E → ℝ, ContinuousOn f D → ConvexOn ℝ D f →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) → ν = μ

noncomputable def Boundary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (D : Set E) (μ : SignedMeasure E) : Prop :=
  Maximal D (μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart)

noncomputable def Evaluation {E : Type} [MeasurableSpace E] (μ : SignedMeasure E)
    (f : E → ℝ) : ℝ :=
  (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
    ∫ x, f x ∂μ.toJordanDecomposition.negPart

def AffineOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) (f : E → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    f (a • x + b • y) = a * f x + b * f y

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (D : Set E),
    IsCompact D → Convex ℝ D → ∀ μ ν : SignedMeasure E,
    Boundary D μ → Boundary D ν →
    (∀ f : E → ℝ, ContinuousOn f D → AffineOn D f → Evaluation μ f = Evaluation ν f) →
    μ = ν := by sorry

end OMA.S_mo_314348
