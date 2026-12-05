import Mathlib

/-!
# OEIS A225053: second terms of continued fractions of the power towers e, e^e, e^e^e, ...

Source: https://oeis.org/A225053
Credit: Sudharsan Rajendiran

A225053 gives the second terms of the continued fractions of the power towers e, e^e, e^e^e, ...
The entry records the conjecture (unproved) that none of these power towers is an integer. We state:
for every n ≥ 1, the tower of n e's is not an integer.

Conventions: tower 0 = 1 and tower (n + 1) = exp (tower n), so tower 1 = e, tower 2 = e^e, ...
-/

namespace OMA.S_oeis_a225053

/-- The power tower of n copies of e (tower 0 = 1). -/
noncomputable def tower : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.exp (tower n)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ z : ℤ, tower n ≠ z := by
  sorry

end OMA.S_oeis_a225053
