import Mathlib

/-! Source: https://mathoverflow.net/questions/448883 -/

namespace OMA.S_mo_448883

open Filter MeasureTheory
open scoped Topology

/-- Mathlib's derivative is zero at every point of nondifferentiability. -/
def BaireOne (g : ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ → ℝ, (∀ n, Continuous (u n)) ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))

theorem main :
    (∀ f : ℝ → ℝ, (∀ᵐ x ∂volume, DifferentiableAt ℝ f x) → Measurable (deriv f)) ∧
    (∃ f : ℝ → ℝ, (∀ᵐ x ∂volume, DifferentiableAt ℝ f x) ∧ ¬ BaireOne (deriv f)) := by sorry

end OMA.S_mo_448883
