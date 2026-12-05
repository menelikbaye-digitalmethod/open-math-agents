import Mathlib

/-!
# OEIS A356430: least unused number sharing a factor with the number of divisors of the previous term

Source: https://oeis.org/A356430
Credit: Sudharsan Rajendiran

A356430: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number not occurring
earlier that shares a factor with the number of divisors of a(n-1). The entry (Scott R. Shannon,
Aug 2022) conjectures that the sequence is a permutation of the positive integers, and states that
in the first 100000 terms the only fixed points are 1, 2 and 9 and it is likely no more exist.
We state both.

Conventions: sharing a factor means `1 < gcd`; the number of divisors of `x` is
`x.divisors.card`. `terms k` is the list of the first `k + 2` terms, newest first
(`terms 0 = [2, 1]`); `next l` is the least positive `m` not in `l` with
`1 < gcd m (number of divisors of l.head)` (it exists, since every term is at least `2` from
`a(2)` on, so its number of divisors is at least `2`). `a n` (offset 1) reads the `n`-th term;
`a 0` is junk and excluded from the statement.
-/

namespace OMA.S_oeis_a356430

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0).divisors.card}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356430(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      {n | 1 ≤ n ∧ a n = n} = ({1, 2, 9} : Set ℕ) := by
  sorry

end OMA.S_oeis_a356430
