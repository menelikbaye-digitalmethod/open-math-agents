import Mathlib

/-!
The question asks in what range the LLL algorithm finds Diophantine approximations. The range is
measured against Dirichlet's approximation theorem, which this file states: for every real ξ and
n ≥ 1 there are integers j, k with 0 < k ≤ n and |kξ - j| ≤ 1/(n + 1).

Source: https://mathoverflow.net/questions/240288
-/

namespace OMA.S_mo_240288

/-- Dirichlet's approximation theorem. -/
theorem main : ∀ (ξ : ℝ) (n : ℕ), 0 < n →
    ∃ j k : ℤ, 0 < k ∧ k ≤ n ∧ |(k : ℝ) * ξ - j| ≤ 1 / (n + 1) := by
  sorry

end OMA.S_mo_240288
