import Mathlib

/-!
# OEIS A294643

A294643: Length (= size) of the orbit of n under the "3x+1" map A006370: x -> x/2 if even, 3x+1 if odd.
a(n) = -1 in case the orbit would be infinite.

Source: https://oeis.org/A294643 (offset 0; data 1, 3, 3, 8, 3, 6, 9, 17, 4, 20, ...)

Claim (comment in the entry, verbatim): "The famous "3x+1 problem" or Collatz conjecture (also attributed to
other names) states that for f = A006370, the trajectory (f^k(x); k >= 0) always ends in the cycle
1 -> 4 -> 2 -> 1, for any integer starting value x >= 0."

Formalization: `f` is the map A006370 on the natural numbers, and "the trajectory ends in the cycle
1 -> 4 -> 2 -> 1" is stated as "some iterate of `f` at `x` equals 1" (the cycle is entered exactly when 1
is reached, since f(1) = 4, f(4) = 2, f(2) = 1). The range is the one written in the comment, x >= 0.

Note: as written this fails at x = 0, since f(0) = 0 (the entry's own example: a(0) = 1 = #{0}). The
intended range x >= 1 is the Collatz conjecture and stays open.
-/

namespace OMA.S_oeis_a294643

/-- The "3x+1" map A006370: x -> x/2 if x is even, 3x+1 if x is odd. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

theorem main : ∀ x : ℕ, 0 ≤ x → ∃ k : ℕ, f^[k] x = 1 := by
  sorry

end OMA.S_oeis_a294643
