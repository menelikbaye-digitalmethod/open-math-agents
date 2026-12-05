import Mathlib

/-!
# Exponential families closed under affine transformations

Source: https://mathoverflow.net/questions/414620
Credit: @marcusbuffett
-/

namespace OMA.S_mo_414620

open scoped BigOperators

open MeasureTheory

noncomputable def exponentialTilt {k n : ℕ} (μ : Measure (Fin k → ℝ))
    (φ : Fin n → (Fin k → ℝ) → ℝ) (C : ℝ) (x : Fin n → ℝ) :
    Measure (Fin k → ℝ) :=
  μ.withDensity fun ω => ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω))

def InFamily {k n : ℕ} (μ : Measure (Fin k → ℝ))
    (φ : Fin n → (Fin k → ℝ) → ℝ) (U : Set (Fin n → ℝ))
    (ν : Measure (Fin k → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ C > 0, ∃ x ∈ U, ν = exponentialTilt μ φ C x

/-- If arbitrary affine maps are allowed, closure occurs exactly in dimension
zero, independently of the sufficient statistics and the parameter set. -/
theorem main : ∀ (k n : ℕ) (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (φ : Fin n → (Fin k → ℝ) → ℝ) (hφ : ∀ i, Measurable (φ i))
    (U : Set (Fin n → ℝ)) (_hopen : IsOpen U) (_hconv : Convex ℝ U) (hU : 0 ∈ U),
    (∀ (ν : Measure (Fin k → ℝ)), InFamily μ φ U ν →
      ∀ (A : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (b : Fin k → ℝ),
        InFamily μ φ U (ν.map (fun x => A x + b))) ↔ k = 0 := by
  sorry

end OMA.S_mo_414620
