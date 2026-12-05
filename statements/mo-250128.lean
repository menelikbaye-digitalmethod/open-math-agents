import Mathlib

/-!
# Integrality of a Riccati-type recurrence

Source: https://mathoverflow.net/questions/250128

Credit: @max-otc

Claim: with x_1 = 1 and x_n = (x_{n-1} + n) / (1 - n x_{n-1}) for n ≥ 2, x_n is not an integer for any n ≥ 5.
Conventions: x is valued in ℚ and indexed from 1 (the value at 0 is an unused placeholder). Lean's division by zero is not used in the source and is assumed not to occur.
Not stated here: the special case x_n ≠ 1 for n ≥ 2 (it follows from the main claim, and the main claim is the one stated).
-/

namespace OMA.S_mo_250128

/-- The sequence x_1 = 1, x_n = (x_{n-1} + n) / (1 - n x_{n-1}); index 0 is an unused placeholder. -/
def x : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | (n + 2) => (x (n + 1) + ((n : ℚ) + 2)) / (1 - ((n : ℚ) + 2) * x (n + 1))

theorem main : ∀ n : ℕ, 5 ≤ n → ¬ ∃ z : ℤ, x n = (z : ℚ) := by
  sorry

end OMA.S_mo_250128
