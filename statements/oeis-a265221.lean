import Mathlib

/-!
# A265221: Number of steps needed to enter the cycle in the double '5x+1' and '3x+1' problem.

Source: https://oeis.org/A265221
Credit: @MBMMurad

The process (from the entry): start with any positive number n. Step 1: divide by 2 until the
result is odd, then multiply by 5 and add 1 (an odd n is multiplied at once); call the result r1.
Step 2: divide r1 by 2 until the result is odd, then multiply by 3 and add 1 (an odd r1 is
multiplied at once); call the result r2. Step 3: go to step 1 with n = r2.

Conjecture (stated in A265221): "the process always stabilize[s]"; equivalently, a divergent
trajectory "cannot occur".

Formalization notes:
* `T n = r2` is one round (steps 1 and 2). The process from `n` stabilizes exactly when the orbit
  `n, T n, T (T n), ...` is eventually periodic, i.e. `T^[i] n = T^[j] n` for some `i < j`: a round
  is finitely many elementary operations (halvings, `5x+1`, `3x+1`), and every round starts again
  with step 1. An orbit of positive integers that is not eventually periodic takes infinitely many
  distinct values, i.e. diverges.
* Reading check: the entry's example 1 -> 6 -> 3 -> 10 -> 5 -> 26 -> 13 -> 40 -> 20 is
  `T 1 = 10`, `T 10 = 40`, `T 40 = 40`, with odd numbers getting 5x+1 and 3x+1 alternately. Counting
  elementary operations until the first repeated (value, next multiplier) state reproduces 9991 of
  the 10000 b-file terms; the other 9 (n = 36 * 2^k) differ only in how the step count treats the
  start value reappearing at the other multiplier. All n up to 200000 reach one of the cycles
  through 22, 28 or 40.
-/

namespace OMA.S_oeis_a265221

/-- Divide by 2 until the result is odd (`oddPart 0 = 0`). -/
def oddPart (m : ℕ) : ℕ :=
  if h : m ≠ 0 ∧ 2 ∣ m then oddPart (m / 2) else m
decreasing_by omega

/-- One round of the double '5x+1' and '3x+1' process: halve until odd, apply `5x+1`, halve until
odd, apply `3x+1`. -/
def T (n : ℕ) : ℕ :=
  3 * oddPart (5 * oddPart n + 1) + 1

/-- The process stabilizes for every positive start. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  sorry

end OMA.S_oeis_a265221
