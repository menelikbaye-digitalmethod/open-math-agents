import Mathlib

/-!
# OEIS A396066: least unused k with a(n-1)^4 + k^4 prime

Source: https://oeis.org/A396066
Credit: Sudharsan Rajendiran

A396066 (offset 1): `a(1) = 1`; for `n ≥ 2`, `a(n)` is the smallest positive integer not already in
the sequence such that `a(n)^4 + a(n-1)^4` is prime. The OEIS entry conjectures that the sequence is
a permutation of the positive integers.

Conventions: the next term is the `sInf` of the set of admissible `k` (if that set were ever empty,
`sInf` would give `0`, which is not a positive integer, so the stated conjecture also asserts that
the sequence never gets stuck). `terms k` lists the first `k + 1` terms, newest first, and `a n` is
the head of `terms (n - 1)` for `n ≥ 1`; `a 0 = 0` is a placeholder outside the offset. A permutation
of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a396066

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ (l.headD 0 ^ 4 + k ^ 4).Prime}

/-- The first `k + 1` terms of A396066, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A396066(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a396066
