import Mathlib

/-!
# OEIS A247225: a(n) = n if n <= 3, a(4)=5, otherwise the smallest number not occurring earlier having at least one common factor with a(n-3), but none with a(n-1)*a(n-2)

Source: https://oeis.org/A247225
Credit: Sudharsan Rajendiran

A247225 (offset 1) has `a(1..4) = 1, 2, 3, 5`, and for `n ≥ 5`, `a(n)` is the smallest positive
integer not occurring earlier with `gcd(a(n), a(n-3)) > 1` and `gcd(a(n), a(n-1) * a(n-2)) = 1`.
Conjectured in the entry (Vladimir Shevelev, 2014-2015): the sequence is a permutation of the
positive integers, and (verified for `n ≤ 2000`) for every `n ≥ 1`, `a(3n-1)` is even while
`a(3n)` and `a(3n-2)` are odd. Both conjectures are stated as a conjunction.

Conventions: `terms k` is the list of the first `k + 4` terms, newest first. The next term is an
`sInf` of a set of positive integers (if that set were ever empty, `sInf` would give `0`, which
would make the permutation claim false). `a n` reads term `n` (1-indexed); `a 0 = 0` is junk.
-/

namespace OMA.S_oeis_a247225

/-- The next term after the list `l` (newest first): the least positive `m` not in `l` sharing
a factor with `l[2] = a(n-3)` and coprime to `l[0] * l[1] = a(n-1) * a(n-2)`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧ Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1}

/-- The first `k + 4` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A247225(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      ∀ n : ℕ, 1 ≤ n → Even (a (3 * n - 1)) ∧ Odd (a (3 * n)) ∧ Odd (a (3 * n - 2)) := by
  sorry

end OMA.S_oeis_a247225
