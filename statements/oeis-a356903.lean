import Mathlib

/-!
# OEIS A356903: smallest unused number coprime to the previous tau(a(n)) terms

Source: https://oeis.org/A356903
Credit: Sudharsan Rajendiran

A356903 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not
occurring earlier such that `a(n)` is coprime to the previous `tau(a(n))` terms, where `tau` is the
number-of-divisors function (A000005). Scott R. Shannon conjectured that the sequence is a permutation
of the positive integers.

Conventions: `terms k` lists the first `k + 2` terms, newest first, so `l.getD j 0` is the term `j + 1`
positions back. A candidate `m` must be coprime to the previous `tau(m)` terms; when fewer than `tau(m)`
terms precede it, it must be coprime to all of them (this reproduces the OEIS data). The set of
admissible `m` is always nonempty (any prime larger than all earlier terms works), and the next term
is its `sInf`. A permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a356903

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    ∀ j : ℕ, j < (Nat.divisors m).card → j < l.length → Nat.Coprime m (l.getD j 0)}

/-- The first `k + 2` terms of A356903, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356903(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a356903
