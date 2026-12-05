import Mathlib

/-!
# A rational cycle in the negative rational Collatz problem (OEIS A224300)

Source: https://oeis.org/A224300
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

The generalized Collatz map on rationals with odd denominator divides by `2` when the reduced
numerator is even, and otherwise applies `x ↦ 3*x + 1`. The source asks whether every initial value
`1/(2*n+1)` with negative integer `n` eventually reaches a cycle.

The displayed example for `-1/7` enters the cycle
`10/7 → 5/7 → 22/7 → 11/7 → 40/7 → 20/7 → 10/7`.

Formalized: every step of the displayed trajectory from `-1/7`, including the closing step of the
cycle. NOT formalized: the exact length count used in the sequence, the trajectory classes of other
initial values, or the open conjecture that every such trajectory reaches a cycle.
-/

namespace OMA.S_oeis_a224300

/-- The numerator-parity Collatz map on rationals. -/
def collatzRat (x : ℚ) : ℚ := if (2 : ℤ) ∣ x.num then x / 2 else 3 * x + 1

/-- The trajectory of `-1/7` enters the displayed six-term rational cycle. -/
theorem main :
    collatzRat ((-1/7 : ℚ)) = 4/7 ∧
    collatzRat ((4/7 : ℚ)) = 2/7 ∧
    collatzRat ((2/7 : ℚ)) = 1/7 ∧
    collatzRat ((1/7 : ℚ)) = 10/7 ∧
    collatzRat ((10/7 : ℚ)) = 5/7 ∧
    collatzRat ((5/7 : ℚ)) = 22/7 ∧
    collatzRat ((22/7 : ℚ)) = 11/7 ∧
    collatzRat ((11/7 : ℚ)) = 40/7 ∧
    collatzRat ((40/7 : ℚ)) = 20/7 ∧
    collatzRat ((20/7 : ℚ)) = 10/7 := by
  sorry

end OMA.S_oeis_a224300
