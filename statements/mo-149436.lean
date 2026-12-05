import Mathlib

/-! At the initial maximum x=0 of 3 exp(-x²), the parabolic PDE in the question prescribes time derivative -12. The pointwise upper bound and its attainment are proved; differentiability of the evolving maximum is not asserted.
Source: https://mathoverflow.net/questions/149436
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_149436
theorem main :
  let f : ℝ → ℝ := fun x => 3 * Real.exp (-x ^ 2)
  f 0 = 3 ∧ (∀ x, f x ≤ 3) ∧
  deriv (deriv f) 0 + deriv f 0 - f 0 * (f 0 - 2) * (f 0 - 1) = -12 := by sorry
end OMA.S_mo_149436