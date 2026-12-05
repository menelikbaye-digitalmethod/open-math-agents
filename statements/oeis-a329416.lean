import Mathlib

/-!
# OEIS A329416: exactly two prime sums among pairwise sums of any ten consecutive terms

Source: https://oeis.org/A329416
Credit: Sudharsan Rajendiran

A329416 is the lexicographically earliest sequence of distinct positive numbers such that among the
pairwise sums of any ten consecutive terms there are exactly two prime sums. M. F. Hasler
conjectured (Nov 2019) that it is a permutation of the positive integers.

Conventions: offset 1. We follow the PARI program of the entry, which produces the listed data:
the first nine terms are `1, 2, 3, 7, 13, 19, 23, 25, 31` (as derived in the entry's example), and
from `a(10)` on each term is the least positive integer `k` not used so far such that the ten
numbers formed by `k` and the nine preceding terms have exactly two prime pairwise sums (over the
45 pairs of positions). `terms k` is the list `[a(k+9), ..., a(1)]` (newest first). If no admissible
value existed, `sInf` would return the junk value 0, which would break the permutation claim.
-/

namespace OMA.S_oeis_a329416

/-- The number of pairs of positions `i < j` of `L` whose entries sum to a prime. -/
def primePairs (L : List ℕ) : ℕ :=
  ((Finset.range L.length ×ˢ Finset.range L.length).filter
    (fun p => p.1 < p.2 ∧ (L.getD p.1 0 + L.getD p.2 0).Prime)).card

/-- The least unused `k` such that `k` and the nine newest terms of `l` have exactly two prime
pairwise sums. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ primePairs (k :: l.take 9) = 2}

/-- `terms k = [a(k+9), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [31, 25, 23, 19, 13, 7, 3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A329416(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A329416 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329416
