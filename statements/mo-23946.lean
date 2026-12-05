import Mathlib

/-!
The question asks for elementary functions whose zeros are exactly the positive integers. This
file states the classical model such constructions start from: sin(πx) vanishes exactly at the
integers.

Source: https://mathoverflow.net/questions/23946
-/

namespace OMA.S_mo_23946

/-- sin(πx) = 0 exactly when x is an integer. -/
theorem main : ∀ x : ℝ, Real.sin (Real.pi * x) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  sorry

end OMA.S_mo_23946
