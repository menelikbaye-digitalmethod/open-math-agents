import Mathlib

/-!
# OEIS A357574: pairs summing to a power of 2 among n consecutive odd numbers

Source: https://oeis.org/A357574
Credit: Sudharsan Rajendiran

A357574(n) is the maximum number of pairs that sum to a power of 2 in a set of `n` consecutive
odd numbers. The entry conjectures: `a(n+1) - a(n) = k`, where, if `n` is even, then
`A129868(k-1) < n < A129868(k)`, and if `n` is odd, then `A020515(k) ≤ n < A020515(k+1)`.
Here `A129868(j) = 2^(2j+1) - 2^j - 1` (binary palindromes with a single 0 bit, offset 0) and
`A020515(j) = 4^j - 2^j + 1` (offset 0).

We state only the case of even `n`. The case of odd `n`, read with the offsets of A020515 as
printed, already fails at `n = 1` (`a(2) - a(1) = 1`, while `A020515(0) ≤ 1 < A020515(1)` gives
`k = 0`), and we do not state a corrected version.

Conventions: as in the example of the entry, the odd numbers may be negative: a set of `n`
consecutive odd numbers is `{s, s + 2, ..., s + 2(n-1)}` for an odd integer `s`. A pair is a pair
of two distinct elements, and a power of 2 is `2^j` with `j ≥ 0`. The maximum is an `sSup` over
all odd `s` (the counts are bounded by `n^2`).
-/

namespace OMA.S_oeis_a357574

open Classical in
/-- The number of pairs `i < j < n` with `(s + 2i) + (s + 2j)` a power of 2. -/
noncomputable def pairCount (s : ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧
    ∃ j : ℕ, (s + 2 * p.1) + (s + 2 * p.2) = 2 ^ j)).card

/-- A357574(n): the maximum of `pairCount s n` over odd integers `s`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {c | ∃ s : ℤ, Odd s ∧ pairCount s n = c}

/-- A129868(j) = 2^(2j+1) - 2^j - 1. -/
def A129868 (j : ℕ) : ℕ := 2 ^ (2 * j + 1) - 2 ^ j - 1

theorem main : ∀ n k : ℕ, 1 ≤ n → Even n → 1 ≤ k → A129868 (k - 1) < n → n < A129868 k →
    a (n + 1) - a n = k := by
  sorry

end OMA.S_oeis_a357574
