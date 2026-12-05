import Mathlib

/-! Source: https://mathoverflow.net/questions/302846 -/

namespace OMA.S_mo_302846

open MeasureTheory
open scoped ENNReal

/-- The square of the L¹ norm, written on representatives. -/
noncomputable def functional (u : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ x, |u x|) ^ 2)

/-- A nonlinear translation-invariant functional that has no integral
representation by a nonnegative Borel density of the value and gradient,
even when tested only on smooth compactly supported functions. -/
theorem main :
    (∀ (u v : ℝ → ℝ), u =ᵐ[volume] v → functional u = functional v) ∧
    (∀ (u : ℝ → ℝ) (z : ℝ), functional (fun x => u (x - z)) = functional u) ∧
    ¬ ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
        functional u = ∫⁻ x, f (u x, deriv u x) := by sorry

end OMA.S_mo_302846
