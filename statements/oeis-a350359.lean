import Mathlib

/-!
# OEIS A350359: Earliest sequence of distinct positive integers with the coprimality pattern of 1, 2, 3, 4

Source: https://oeis.org/A350359
Credit: Sudharsan Rajendiran

A350359 (offset 1) is the lexicographically earliest infinite sequence of distinct positive
integers such that for any four consecutive terms `a, b, c, d`, `d` is prime to `a` and `c`, but
not to `b`. The entry proves that a continuation always exists, so the sequence is obtained
greedily: `a(1), a(2), a(3) = 1, 2, 3` and each later term is the least positive integer not yet
used that is coprime to the terms three and one places back and not coprime to the term two places
back. The entry conjectures that the sequence is a permutation of the positive integers in which
the primes appear in their natural order.

Conventions: `terms k` lists the first `k + 3` terms, newest first, and the next term is the `sInf`
of the (nonempty) set of admissible values. `a 0 = 0` is a placeholder outside the offset. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; primes in
natural order means that prime terms increase with the index.
-/

namespace OMA.S_oeis_a350359

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd (l.getD 2 0) k = 1 ∧ 1 < Nat.gcd (l.getD 1 0) k ∧
    Nat.gcd (l.getD 0 0) k = 1}

/-- The first `k + 3` terms of A350359, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A350359(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a350359
