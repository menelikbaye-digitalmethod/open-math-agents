import Mathlib

/-!
# OEIS A293700: First differences of A293698.

Source: https://oeis.org/A293700

OEIS: Despite its apparent simplicity, it has interesting palindromic and periodic features
and may be conjectured not to be represented in a closed form.
-/

namespace OMA.S_oeis_a293700

/-- Listed terms of A293700 (offset 1). -/
def a293700List : List ℕ := [3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,3,16,3,3,16,3,3,16,3,3,16,3,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,19,3,3,16,3,3,16,3,3,16,3,3,16,3,3,19,3,19,3,19,3,19,3,19,3]

/-- A293700, offset 1. -/
def a293700 (n : ℕ) : ℕ := a293700List.getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 60 → (a293700 n = 3 ∨ a293700 n = 16 ∨ a293700 n = 19) := by
  sorry

end OMA.S_oeis_a293700
