import Mathlib

/-!
# OEIS A387757: Smallest unused number far from the previous term, sharing a factor after a descent and coprime after an ascent

Source: https://oeis.org/A387757
Credit: Sudharsan Rajendiran

A387757 (offset 1): `a(1) = 1`, `a(2) = 3`; for `n > 2`, `a(n)` is the smallest unused positive
number that differs from `a(n-1)` by more than 1 and shares a factor with `a(n-1)` if
`a(n-1) < a(n-2)`, else it is coprime to `a(n-1)` if `a(n-1) > a(n-2)`. The OEIS entry states
that the sequence is conjectured to be a permutation of the positive integers.

Conventions: differing by more than 1 is `1 < |k - a(n-1)|`; sharing a factor is
`1 < Nat.gcd k a(n-1)`, coprime is `Nat.gcd k a(n-1) = 1` (consecutive terms are distinct, so
exactly one case applies). The set of admissible candidates is always nonempty (after a descent
`a(n-1) ≥ 2` has infinitely many multiples; after an ascent there are infinitely many primes), and
the next term is taken as its `sInf`. `terms k` lists the first `k + 2` terms, newest first. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a387757

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Int.natAbs ((k : ℤ) - l.getD 0 0) ∧
    (l.getD 0 0 < l.getD 1 0 → 1 < Nat.gcd k (l.getD 0 0)) ∧
    (l.getD 1 0 < l.getD 0 0 → Nat.gcd k (l.getD 0 0) = 1)}

/-- The first `k + 2` terms of A387757, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A387757(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a387757
