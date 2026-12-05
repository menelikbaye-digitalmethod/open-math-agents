import Mathlib

/-!
# OEIS A356432: Smallest unused number sharing a factor with a(n-1) + d(a(n-1))

Source: https://oeis.org/A356432
Credit: Sudharsan Rajendiran

A356432 (offset 1; data 1, 2, 4, 7, 3, 5, 14, 6, ...): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest
positive number not occurring earlier that shares a factor with `a(n-1)` plus the number of divisors
of `a(n-1)`. The OEIS entry states that the sequence is conjectured to be a permutation of the
positive integers.

Conventions: the number of divisors is `(Nat.divisors m).card`; sharing a factor is
`1 < Nat.gcd k t`. `terms j` lists the first `j + 1` terms, newest first; the next term is the `sInf`
of the admissible numbers (always nonempty, since `t = a(n-1) + d(a(n-1)) ≥ 2` and its unused
multiples are admissible). A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a356432

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0 + (Nat.divisors (l.headD 0)).card)}

/-- The first `j + 1` terms of A356432, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => next (terms j) :: terms j

/-- A356432(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a356432
