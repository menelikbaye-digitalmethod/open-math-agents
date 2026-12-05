import Mathlib

/-!
# OEIS A329452: exactly two primes among pairwise sums of any four consecutive terms

Source: https://oeis.org/A329452
Credit: Sudharsan Rajendiran

A329452 is the lexicographically earliest sequence of distinct nonnegative integers such that
there are exactly two primes among the 6 pairwise sums of any four consecutive terms. The entry
conjectures that it is a permutation of the nonnegative integers.

Conventions: we use the greedy construction of the PARI program in the entry, which produces the
listed data: a(0), a(1), a(2) = 0, 1, 2, and each later term is the least nonnegative integer not
already used such that, together with the three preceding terms x, y, z, exactly two of the six
sums x+y, x+z, y+z, k+x, k+y, k+z are prime. `terms k` is the list of the first `k + 3` terms,
newest first. If no admissible value existed, `sInf` would return the junk value 0 (already used,
so the permutation claim would fail). Offset 0 as in OEIS.
-/

namespace OMA.S_oeis_a329452

/-- The least unused `k` such that the window of the last three terms of `l` and `k` has exactly
two prime pairwise sums. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | k ∉ l ∧
    (([l.getD 0 0 + l.getD 1 0, l.getD 0 0 + l.getD 2 0, l.getD 1 0 + l.getD 2 0,
      k + l.getD 0 0, k + l.getD 1 0, k + l.getD 2 0].filter fun s => decide s.Prime).length = 2)}

/-- `terms k` is the list `[a(k+2), ..., a(1), a(0)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1, 0]
  | k + 1 => next (terms k) :: terms k

/-- A329452(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD n 0

/-- Conjecture: A329452 is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329452
