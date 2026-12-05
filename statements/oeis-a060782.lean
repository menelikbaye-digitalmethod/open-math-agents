import Mathlib

/-!
# A060782: degree of the curve C(n) relative to triangle ABC, with
# (x^n - b^n)(y^n - c^n)(z^n - a^n) = (x^n - c^n)(y^n - a^n)(z^n - b^n),
# x, y, z the distances from the variable point to A, B, C.

Source: https://oeis.org/A060782

Conjecture: a(n) = 2n-1 for n even; a(n) = 16n-2 for n odd.

Conventions: offset 1. The definition is the conjectured closed form, not the geometric degree.
-/

namespace OMA.S_oeis_a060782

/-- Conjectured closed form of A060782 (offset 1). -/
def a (n : ℕ) : ℤ := if n % 2 = 0 then 2 * (n : ℤ) - 1 else 16 * (n : ℤ) - 2

/-- For n ≥ 1: a(n) = 2n-1 when n is even, and a(n) = 16n-2 when n is odd. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (Even n → a n = 2 * (n : ℤ) - 1) ∧ (Odd n → a n = 16 * (n : ℤ) - 2) := by
  sorry

end OMA.S_oeis_a060782
