import Mathlib

/-!
# A118740: Let L_n be the infinite sequence formed by starting with 1 and repeatedly placing the first digit at the end of the number and adding n to get the next term. Sequence gives number of steps for L_n to enter a cycle, or -1 if no cycle is ever reached.

Source: https://oeis.org/A118740
Credit: @sobrien032

"It is conjectured that L_n always reaches a cycle."

The OEIS offset is 1,2. The addend n ranges from 1 upward, and the second offset
component records that the second listed value is the first with absolute value
greater than 1. Within each orbit, k counts steps from the seed, so L n 0 = 1.

For a positive term x, d = 10 ^ Nat.log 10 x is the place value of its first
decimal digit. Integer division gives that digit as x / d. The recurrence
moves it to the end by calculating 10 * (x % d) + x / d and then adding n,
as in the entry's Maple code. Leading zeros after rotation have no effect on
the integer value, and a one-digit number rotates to itself. Rotation at zero
is defined by the same formula, giving zero.

A cycle is a periodic tail beginning at some step k ≥ 0, with positive period
p. The tabulated statistic is the least such k, or -1 if no such k exists.
The conjecture asks for existence of the periodic tail for every n in range.
The entry separately lists empirical formulas for a(10^k), a(2 * 10^k),
a(2 * 10^k - 1), a(10^k + 1), and a(2 * 10^k + 1), where a denotes the
tabulated statistic.
-/

namespace OMA.S_oeis_a118740

/-- Move the leading decimal digit to the units place. -/
def rotate (x : ℕ) : ℕ :=
  let d := 10 ^ Nat.log 10 x
  10 * (x % d) + x / d

/-- The value after k steps, with fixed addend n. -/
def L (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rotate (L n k) + n

/-- For each positive addend, the orbit eventually becomes periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k p : ℕ, 0 < p ∧ ∀ j : ℕ, k ≤ j → L n (j + p) = L n j := by
  sorry

end OMA.S_oeis_a118740
