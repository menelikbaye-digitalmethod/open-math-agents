import Mathlib

/-!
# OEIS A342326: Smallest number that is a sum of two distinct nonzero triangular numbers in exactly n ways

Source: https://oeis.org/A342326
Credit: Sudharsan Rajendiran

A342326(n) is the smallest nonnegative integer that can be written as a sum of two distinct nonzero
triangular numbers in exactly `n` ways, or `-1` if no such integer exists; offset 0, data
`0, 4, 16, 81, 471, 2031, 1381, ...`. Robert G. Root (Mar 2021) conjectured that `a(n)` is positive
for every positive integer `n`, i.e. that for every `n >= 1` some integer has exactly `n` such
representations (such an integer is automatically positive, and the least one is `a(n)`). This is
the statement formalized here; the second, informal part of the conjecture (about an indexed family
of sequences) is not formalized.

Conventions: the `k`-th triangular number is `k(k+1)/2`; a representation of `m` is a pair
`(i, j)` with `1 <= i < j` and `T(i) + T(j) = m`, so unordered sums of two distinct nonzero triangular
numbers are counted once each (`i, j <= m` holds automatically, giving a finite search range).
-/

namespace OMA.S_oeis_a342326

/-- The `k`-th triangular number `k(k+1)/2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The number of ways to write `m` as `T(i) + T(j)` with `1 <= i < j` (A307597). -/
def reps (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p => p.1 < p.2 ∧ tri p.1 + tri p.2 = m).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, reps m = n := by
  sorry

end OMA.S_oeis_a342326
