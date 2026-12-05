import Mathlib

/-!
# OEIS A363162: Smallest unused number with as many distinct prime factors as the sum of the previous two terms

Source: https://oeis.org/A363162
Credit: Sudharsan Rajendiran

A363162 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number
that has not yet appeared that has the same number of distinct prime divisors as
`a(n-2) + a(n-1)`. The OEIS entry states that the sequence is conjectured to be a permutation of
the positive integers.

Conventions: the number of distinct prime divisors of `m` is `m.primeFactors.card` (so it is `0`
for `m = 1`). The set of admissible candidates is always nonempty (there are infinitely many
numbers with a given number of distinct prime factors), and the next term is taken as its `sInf`.
`terms k` lists the first `k + 2` terms, newest first. A permutation of the positive integers is
stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a363162

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    k.primeFactors.card = (l.getD 0 0 + l.getD 1 0).primeFactors.card}

/-- The first `k + 2` terms of A363162, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A363162(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a363162
