import Mathlib

/-!
# OEIS A358176: least unused number sharing a factor with sigma of the previous term

Source: https://oeis.org/A358176
Credit: Sudharsan Rajendiran

A358176: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier that shares a factor with `sigma(a(n-1))`. The OEIS entry conjectures that the sequence is a
permutation of the positive integers. (The reported fixed points in the first 500000 terms are a
computational observation and are not stated.)

Conventions: sharing a factor means `gcd > 1`; `sigma m` is the sum of the divisors of `m`
(`ArithmeticFunction.sigma 1`). `terms k` is the list of the first `k + 2` terms, newest first, and
`a n` (offset 1) reads term `n` from it. The permutation conjecture is `Set.BijOn a` from the
indices `n ≥ 1` onto the positive integers. The definitions reproduce the listed data (checked
numerically).
-/

namespace OMA.S_oeis_a358176

/-- The next term after the terms `L` (newest first): the least positive `m` not in `L` with
`gcd(m, sigma(L[0])) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (ArithmeticFunction.sigma 1 (L.getD 0 0))}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358176(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358176
