import Mathlib

/-!
# A387030: Irregular triangle read by rows: T(n,k) is the number of primes in the k-th 2-dense sublist of divisors of n, with n >= 1, k >= 1.

Source: https://oeis.org/A387030
Credit: @sobrien032

"It is conjectured that row lengths are given by A237271."

For each positive integer n, list its positive divisors in increasing order. A 2-dense
sublist is a maximal nonempty contiguous segment in which each next divisor is at
most twice the preceding divisor. Read the segments from left to right. Row n
contains one prime count for each segment, including a zero for a segment with no
primes. For 1 ≤ k ≤ the row length, T(n,k) is the list element at index k - 1.
The flattened sequence starts at index 1 (OEIS offset 1,8, with 8 the first
flattened position whose value exceeds 1).

A237271(n), also indexed from n = 1, counts the parts in the symmetric
representation of sigma(n). We use the formula in its Mathematica and Python
programs at https://oeis.org/A237271: one plus the number of consecutive divisor
pairs (d,e) in increasing order for which e is odd and e ≥ 2d. The initial
one is included even when the list of adjacent pairs is empty, as at n = 1.

The conjecture equates the length of the whole row with A237271(n) for every n ≥ 1.
-/

namespace OMA.S_oeis_a387030

/-- The positive divisors in increasing order for n ≥ 1. -/
def sortedDivisors (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)

/-- The prime counts in the maximal 2-dense segments, in divisor order. -/
def row (n : ℕ) : List ℕ :=
  ((sortedDivisors n).splitBy (fun d e => decide (e ≤ 2 * d))).map
    (fun block => block.countP fun d => decide d.Prime)

/-- A237271 via its odd upper divisor formula. -/
def a237271 (n : ℕ) : ℕ :=
  let divisors := sortedDivisors n
  1 + (divisors.zip divisors.tail).countP
    (fun pair => decide (Odd pair.2 ∧ 2 * pair.1 ≤ pair.2))

theorem main : ∀ n : ℕ, 1 ≤ n → (row n).length = a237271 n := by
  sorry

end OMA.S_oeis_a387030
