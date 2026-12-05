import Mathlib

/-!
The question asks whether the graph of the fine representative of a W^{1,2} function on ℝⁿ is
path-connected. This file states the classical case such functions are compared with: the graph of
a continuous function u : ℝⁿ → ℝ is path-connected in ℝⁿ × ℝ.

Source: https://mathoverflow.net/questions/487232
-/

namespace OMA.S_mo_487232

/-- The graph of a continuous function on ℝⁿ is path-connected. -/
theorem main : ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u →
    IsPathConnected {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} := by
  sorry

end OMA.S_mo_487232
