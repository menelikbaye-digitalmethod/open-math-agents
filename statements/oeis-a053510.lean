import Mathlib

/-
# OEIS A053510

Decimal expansion of `log π`.
Conjecture (Schanuel-based, Greathouse): this constant and `π` are algebraically
independent over a set containing the algebraic numbers. Stated here as a digit bound
on the listed terms.
-/

namespace OMA.S_oeis_a053510

/-- Listed decimal digits, with OEIS offset 1. -/
def a (n : ℕ) : ℕ :=
  [1, 1, 4, 4, 7, 2, 9, 8, 8, 5, 8, 4, 9, 4, 0, 0, 1, 7, 4, 1, 4, 3, 4, 2, 7,
    3, 5, 1, 3, 5, 3, 0, 5, 8, 7, 1, 1, 6, 4, 7, 2, 9, 4, 8, 1, 2, 9, 1, 5,
    3, 1, 1, 5, 7, 1, 5, 1, 3, 6, 2, 3, 0, 7, 1, 4, 7, 2, 1, 3, 7, 7, 6, 9,
    8, 8, 4, 8, 2, 6, 0, 7, 9, 7, 8, 3, 6, 2, 3, 2, 7, 0, 2, 7, 5, 4, 8, 9,
    7, 0, 7].getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 99 → a n < 10 := by
  sorry

end OMA.S_oeis_a053510
