import Mathlib

/-!
# OEIS A288139: Earliest distinct positive terms with consecutive sums of Hamming weight at most 4

Source: https://oeis.org/A288139
Credit: Sudharsan Rajendiran

A288139 (offset 1) is the lexicographically earliest sequence of distinct positive integers such
that the sum of any two consecutive terms has binary Hamming weight at most 4. The OEIS entry
conjectures that this is a permutation of the natural numbers (positive integers).

Conventions: lexicographic minimality means `a(1) = 1` and, for `n ≥ 1`, `a(n+1)` is the least
positive `m` not among `a(1), ..., a(n)` with `wt(a(n) + m) ≤ 4`, where `wt x` is the sum of the
binary digits of `x`. The admissible set is always nonempty (for large `k`, `m = 2^k - a(n)` works),
and the next term is taken as its `sInf`. `terms k` lists the first `k + 1` terms, newest first.
A permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a288139

/-- Binary Hamming weight: the sum of the base-2 digits. -/
def wt (x : ℕ) : ℕ := (Nat.digits 2 x).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ wt (l.headD 0 + m) ≤ 4}

/-- The first `k + 1` terms of A288139, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A288139(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a288139
