import Mathlib

/-! Source: https://mathoverflow.net/questions/45135 -/

namespace OMA.S_mo_45135

open Polynomial

/-- A real polynomial of degree at least two without a real fixed point cannot be conjugate to translation on the real line. -/
theorem main : ¬ ∃ (F : ℝ ≃ ℝ) (p : ℝ[X]), 2 ≤ p.natDegree ∧
    (∀ x : ℝ, p.eval x = F (1 + F.symm x)) ∧
    ∀ x : ℝ, p.eval x ≠ x := by sorry

end OMA.S_mo_45135
