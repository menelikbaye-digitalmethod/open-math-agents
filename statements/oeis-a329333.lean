import Mathlib

/-!
# OEIS A329333: exactly one odd prime among the pairwise sums of any three consecutive terms

Source: https://oeis.org/A329333
Credit: Sudharsan Rajendiran

A329333 is the lexicographically earliest sequence of distinct nonnegative integers such that there
is exactly one odd prime among the pairwise sums of any three consecutive terms (offset 0; data 0,
1, 2, 7, 3, 6, 4, 5, 8, 10, ...). The entry (Eric Angelini, M. F. Hasler) conjectures that it is a
permutation of the nonnegative integers, and that restricted to positive indices it is a
permutation of the positive integers.

Conventions: the sequence is built greedily, which is what lexicographically earliest means for a
sequence each of whose terms only has to be compatible with the earlier ones: `a(0) = 0`,
`a(1) = 1` (no restriction applies to them) and `a(n)` is the least unused `m` such that among
`a(n-2) + a(n-1)`, `a(n-2) + m`, `a(n-1) + m` exactly one is an odd prime (counted with
multiplicity). `terms k` is `[a(0), ..., a(k+1)]` in index order. (The greedy construction
reproduces the data and never gets stuck in the first 3000 terms.) The variant obtained by dropping
the word odd is a different sequence and is not stated here.
-/

namespace OMA.S_oeis_a329333

/-- The number of odd primes among `x + y`, `x + m`, `y + m`. -/
def oddPrimes (x y m : ℕ) : ℕ :=
  ([x + y, x + m, y + m].filter fun s => decide (s.Prime ∧ Odd s)).length

/-- The next term after the list `L = [a(0), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ oddPrimes (L.dropLast.getLastD 0) (L.getLastD 0) m = 1}

/-- `terms k = [a(0), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0, 1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A329333(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD n 0

theorem main : Set.BijOn a Set.univ Set.univ ∧ Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329333
