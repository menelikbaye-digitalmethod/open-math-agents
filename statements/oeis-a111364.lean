import Mathlib

/-!
# OEIS A111364: Index of first occurrence of n in A033093 (never 0)

Source: https://oeis.org/A111364
Credit: Sudharsan Rajendiran

A033093(n) (offset 1) is the number of 0's when `n` is written in base `b` for `2 ≤ b ≤ n+1`
(digits counted over all these bases together). A111364(n) is the index of the first occurrence of
`n` in A033093, or `0` if not present. The entry conjectures that A111364 contains no zeros, that
is, A033093 is onto the nonnegative integers. We state this: every `m ≥ 0` equals A033093(n) for
some `n ≥ 1`.

Conventions: `Nat.digits b n` is the list of base-`b` digits of `n` (no leading zeros), and the
number of zeros is `List.count 0`.
-/

namespace OMA.S_oeis_a111364

/-- A033093(n): the number of zero digits of `n` in all bases `2 ≤ b ≤ n + 1`. -/
def z (n : ℕ) : ℕ := ∑ b ∈ Finset.Icc 2 (n + 1), (Nat.digits b n).count 0

theorem main : ∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  sorry

end OMA.S_oeis_a111364
