import Mathlib

/-! Source: https://mathoverflow.net/questions/474411, for the kernel
k(t,s) = -1/t given in the question. -/

namespace OMA.S_mo_474411

open MeasureTheory Set

/-- A bounded continuous solution on (0,1] for the kernel -1/t. The values
outside (0,1] do not affect the equation. -/
def Solves (f x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ioc 0 1) ∧ (∃ M : ℝ, ∀ t ∈ Ioc 0 1, |x t| ≤ M) ∧
    ∀ t ∈ Ioc 0 1, x t - (∫ s in 0..t, x s) / t = f t

/-- When f(t)/t admits a continuous extension to zero, all bounded continuous
solutions are the explicit primitive formula plus a constant. -/
theorem main : ∀ (g x : ℝ → ℝ), Continuous g →
    (Solves (fun t => t * g t) x ↔
      ∃ b : ℝ, ∀ t ∈ Ioc 0 1, x t = t * g t + (∫ s in 0..t, g s) + b) := by sorry

end OMA.S_mo_474411
