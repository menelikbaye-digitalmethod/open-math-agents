import Mathlib

/-!
# OEIS A354687: Smallest unused number sharing a factor with the previous term, with a new difference

Source: https://oeis.org/A354687
Credit: Sudharsan Rajendiran

A354687 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not
yet appeared that shares a factor with `a(n-1)` and such that the difference `|a(n) - a(n-1)|` is
distinct from all previous differences. The OEIS entry (Scott R. Shannon, Jun 2022) states that the
sequence is conjectured to be a permutation of the positive integers.

Conventions: since no number shares a factor with `a(1) = 1`, the second term is taken as
`a(2) = 2`, as in the data and in the programs of the entry. Sharing a factor with `m` means
`1 < Nat.gcd k m`; the previous differences are `|a(i+1) - a(i)|` over all pairs of consecutive
earlier terms. For `n ≥ 3` the set of admissible candidates is nonempty (the previous term is at
least 2, it has infinitely many multiples, and only finitely many differences are excluded), and
the next term is taken as its `sInf`. `terms k` lists the first `k + 2` terms, newest first. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a354687

/-- The absolute differences of consecutive entries of a list. -/
def diffs (l : List ℕ) : List ℕ :=
  List.zipWith (fun x y => Int.natAbs ((x : ℤ) - y)) l l.tail

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
    Int.natAbs ((k : ℤ) - l.getD 0 0) ∉ diffs l}

/-- The first `k + 2` terms of A354687, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354687(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a354687
