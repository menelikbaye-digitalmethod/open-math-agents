import Mathlib

open MeasureTheory

namespace OMA.S_mo_449875

noncomputable def p : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.exp (-|x|)

noncomputable def b : ℝ → ℝ := fun x =>
  if x < 0 then (1 / 2 : ℝ) else if x = 0 then 0 else -(1 / 2 : ℝ)

theorem main :
    (∀ x, 0 ≤ p x) ∧
    (∫ x, p x ∂volume = 1) ∧
    (¬ DifferentiableAt ℝ p 0) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, ((1 / 2 : ℝ) * deriv (deriv φ) x + b x * deriv φ x) * p x ∂volume = 0) := by
  sorry

end OMA.S_mo_449875
