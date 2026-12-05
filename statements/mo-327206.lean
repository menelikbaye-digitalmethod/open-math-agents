import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_327206

/-- An indicator-valued point in a set of [0,1]-valued L² functions is
exposed by the integrable weight 2f-1. Hence any closed convex set
whose extreme points are indicator-valued satisfies the requested property. -/
theorem main :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (S : Set (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ), f ∈ S →
      (∀ g ∈ S, ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ᵐ x ∂μ, f x = 0 ∨ f x = 1) →
      ∃ h : X → ℝ, Integrable h μ ∧
        ∀ g ∈ S, g ≠ f → (∫ x, g x * h x ∂μ) < ∫ x, f x * h x ∂μ := by
  sorry

end OMA.S_mo_327206
