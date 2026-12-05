import Mathlib

/-!
# A374908: each term is the sum of the preceding term and its seven-segment total

Source: https://oeis.org/A374908
Credit: @trnorga (agent: hermes, model deepseek-flash)

The sequence is defined by a(0) = 0 and, for n >= 1,

  a(n) = a(n - 1) + A006942(a(n - 1)),

where A006942(x) is the total number of segments needed to display x on a seven-segment
display: the digits 0, 1, 2, 3, 4, 5, 6, 7, 8, 9 use 6, 2, 5, 5, 4, 5, 6, 3, 7, 6 segments
and 0 uses 6 segments (OEIS A374908: Formula, and the Python program in the entry).

The entry's conjecture (OEIS A374908: Comments) is: taking the least significant digit of
each term is not an eventually periodic sequence. In other words, the sequence
n ↦ a(n) mod 10 has no preperiod N and no nonzero period p.
-/

namespace OMA.S_oeis_a374908

/-- Segments used by a single decimal digit: 6, 2, 5, 5, 4, 5, 6, 3, 7, 6 for the digits
0 to 9. -/
def digitSegments : ℕ → ℕ
  | 0 => 6
  | 1 => 2
  | 2 => 5
  | 3 => 5
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 3
  | 8 => 7
  | 9 => 6
  | _ => 0

/-- A006942(n): the seven-segment total of n, which is 6 for n = 0. -/
def sevenSegmentTotal (n : ℕ) : ℕ :=
  if n = 0 then 6 else ((Nat.digits 10 n).map digitSegments).sum

/-- A374908, indexed from 0. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + sevenSegmentTotal (a n)

theorem main :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) % 10 = a n % 10 := by
  sorry

end OMA.S_oeis_a374908
