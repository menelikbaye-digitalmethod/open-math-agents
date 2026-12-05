import Mathlib

/-!
# OEIS A384275: least unused number sharing a factor with the previous term and another earlier term

Source: https://oeis.org/A384275
Credit: Sudharsan Rajendiran

A384275: a(1) = 1, a(2) = 2, a(3) = 4; for n > 3, a(n) is the smallest unused positive number that
shares a factor with a(n-1) and at least one other previous term. The entry (Scott R. Shannon,
May 2025) states that in the first 100000 terms the only fixed points are 1, 2, 9 and it is
likely no more exist, and that the sequence is conjectured to be a permutation of the positive
integers. We state both.

Conventions: following the Mathematica program in the entry, the condition on a candidate `m` is
`gcd m (a(n-1)) > 1` and `gcd m (a(j)) > 1` for some `j < n - 1` (the shared factors need not be
the same prime). `terms k` is the list of the first `k + 3` terms, newest first
(`terms 0 = [4, 2, 1]`); `next l` is the least positive `m` not in `l` satisfying the condition
(it always exists, e.g. a large multiple of 2 times the previous term). `a n` (offset 1) reads the
`n`-th term; `a 0` is junk and excluded from the statement.
-/

namespace OMA.S_oeis_a384275

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧ ∃ x ∈ l.tail, 1 < Nat.gcd m x}

/-- The first `k + 3` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A384275(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      {n | 1 ≤ n ∧ a n = n} = ({1, 2, 9} : Set ℕ) := by
  sorry

end OMA.S_oeis_a384275
