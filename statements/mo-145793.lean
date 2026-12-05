import Mathlib

namespace OMA.S_mo_145793

/-- Analytic stuctures on ℝⁿ and the nilpotent ideal of supermanifolds.
https://mathoverflow.net/questions/145793

The complex-analytic question in (a): for each positive complex dimension,
the usual topological complex vector space has a global chart onto the open
unit ball whose complex structure is not equivalent to the standard one.
In fact, no homeomorphism from the standard complex vector space into this
structure is holomorphic in the given chart. -/
theorem main : ∀ n : ℕ, ∃ c : (Fin (n + 1) → ℂ) ≃ₜ Metric.ball (0 : Fin (n + 1) → ℂ) 1,
    ¬ ∃ h : (Fin (n + 1) → ℂ) ≃ₜ (Fin (n + 1) → ℂ),
      Differentiable ℂ (fun z => (c (h z) : Fin (n + 1) → ℂ)) := by
  sorry

end OMA.S_mo_145793
