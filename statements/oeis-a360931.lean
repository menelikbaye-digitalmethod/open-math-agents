import Mathlib

/-!
# OEIS A360931: least unused number whose difference from the previous term shares a factor with the term before

Source: https://oeis.org/A360931
Credit: Sudharsan Rajendiran

A360931: a(1) = 2, a(2) = 3; for n > 2, a(n) is the smallest number greater than 1 that has not
appeared such that |a(n) - a(n-1)| has a common factor with a(n-2). The entry states that in the
first 100000 terms the fixed points are 10, 16, 42, 52, 66 and it is likely no more exist, and
that the sequence is conjectured to be a permutation of the positive integers > 1. We state both.

Conventions: having a common factor means `1 < gcd`. `terms k` is the list of the first `k + 2`
terms, newest first (`terms 0 = [3, 2]`); `next l` is the least `m > 1` not in `l` with
`1 < gcd |m - l[0]| l[1]` (it always exists, e.g. `l[0] + c * l[1]` for large `c`). `a n`
(offset 1) reads the `n`-th term; `a 0` is junk and excluded from the statement.
-/

namespace OMA.S_oeis_a360931

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2]
  | k + 1 => next (terms k) :: terms k

/-- A360931(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m} ∧
      {n | 1 ≤ n ∧ a n = n} = ({10, 16, 42, 52, 66} : Set ℕ) := by
  sorry

end OMA.S_oeis_a360931
