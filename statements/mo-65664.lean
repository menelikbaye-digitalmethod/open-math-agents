import Mathlib

/-!
The question asks whether (ℕ, +, ·) and (ℚ, +, ·) are bi-interpretable, building on Julia Robinson's
definition of ℕ in ℚ. The classical first step of such definitions is stated here: by Lagrange's
four-square theorem the nonnegative integers are exactly the sums of four integer squares, so ℕ is
first-order definable in (ℤ, +, ·).

Source: https://mathoverflow.net/questions/65664
-/

namespace OMA.S_mo_65664

/-- The nonnegative integers are the sums of four squares. -/
theorem main : ∀ n : ℤ, 0 ≤ n ↔ ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  sorry

end OMA.S_mo_65664
