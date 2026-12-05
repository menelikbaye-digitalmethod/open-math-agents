import Mathlib

/-!
# A347834: the array of the positive odd numbers underlying the Collatz tree

Source: https://oeis.org/A347834
Credit: @synrize

A347834 (Wolfdieter Lang, 2021) is an array `A` of the positive odd numbers, read by antidiagonals;
its data line starts

  1, 3, 5, 7, 13, 21, 9, 29, 53, 85, 11, 37, 117, 213, 341, 15, 45, 149, 469, ...

Row `k >= 1` and column `n >= 0` are given by the formulas of the entry (formula section):

  A(k, 0) = 2 * (k + floor(k/3)) - 1   (the positive odd numbers congruent to 1, 3 or 7 mod 8)
  A(k, n) = 4 * A(k, n-1) + 1   for n >= 1,
  equivalently  A(k, n) = 4^n * A(k, 0) + (4^n - 1) / 3.

The entry records as its last comment: the Collatz conjecture can be reduced to the conjecture that
in the directed Collatz tree CT odd each positive odd number appears as a label once, that is, all
entries of the array `A` appear.  This is the claim formalised here: every positive odd number
occurs as an entry `A(k, n)` of the array, for a unique pair `(k, n)` with `k >= 1`.

Reading of the source (conventions made explicit):
* rows are indexed by `k >= 1` and columns by `n >= 0`, as in the formula section of the entry;
* the data line is the antidiagonal reading `T(K, n) = A(K - n, n)` for `K >= 1`, `0 <= n < K`;
* every entry of the array is positive and odd: `A(k, 0)` is odd, and `A(k, n+1) = 4*A(k, n) + 1`
  preserves oddness, so the statement says that the array enumerates the positive odd numbers
  bijectively;
* the entry also remarks that for the numbers congruent to 5 mod 8 the existence and uniqueness of
  the column `n >= 1` can be proved by induction; the statement below is the full claim over all
  positive odd numbers.

Data check: with `A` as defined below, the antidiagonal reading reproduces the data line
`1, 3, 5, 7, 13, 21, 9, 29, 53, 85, 11, 37, 117, 213, 341, 15, 45, 149, 469, 853, 1365`; direct
computation shows that the entries `A(k, n)` with `k >= 1`, `n >= 0`, `A(k, n) <= 2 * 10^6` are
pairwise distinct and cover all `10^6` positive odd numbers up to that bound.
-/

namespace OMA.S_oeis_a347834

/-- A347834(k, n): row `k >= 1` and column `n >= 0` of the array, in closed form.  It is the
iteration of `x -> 4*x + 1` started at `A(k, 0) = 2 * (k + k / 3) - 1`. -/
def A (k n : ℕ) : ℕ :=
  4 ^ n * (2 * (k + k / 3) - 1) + (4 ^ n - 1) / 3

/-- The conjecture of A347834: every positive odd number appears exactly once as a label of the
Collatz tree, that is, as an entry `A(k, n)` of the array, for a unique row `k >= 1` and column
`n >= 0`. -/
theorem main : ∀ N : ℕ, Odd N → ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ A p.1 p.2 = N := by
  sorry

end OMA.S_oeis_a347834
