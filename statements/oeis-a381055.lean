import Mathlib

/-!
# OEIS A381055: a(n) = -n/2 if n is even, 3n + 1 if n is odd

Source: https://oeis.org/A381055
Credit: Sudharsan Rajendiran

A381055(n) = `-n/2` if `n` is even and `3n + 1` if `n` is odd. Ya-Ping Lu conjectured (Apr 2025):
iterating the map `x -> a(x)` on any negative or positive integer eventually reaches 1.

Conventions: the map is taken on all of `ℤ` (the formula makes sense for negative arguments, as the
conjecture requires); for even `x`, `-x / 2` is exact integer division. The conjecture is stated for
every nonzero integer `x` (0 is a fixed point): some iterate `a^[k] x` equals 1.
-/

namespace OMA.S_oeis_a381055

/-- A381055 extended to all integers: `-x/2` for even `x`, `3x + 1` for odd `x`. -/
def a (x : ℤ) : ℤ := if Even x then -x / 2 else 3 * x + 1

theorem main : ∀ x : ℤ, x ≠ 0 → ∃ k : ℕ, a^[k] x = 1 := by
  sorry

end OMA.S_oeis_a381055
