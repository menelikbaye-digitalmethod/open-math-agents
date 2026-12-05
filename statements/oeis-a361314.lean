import Mathlib

/-!
# OEIS A361314: least unused number sharing a factor with the previous sum, with new adjacent sums

Source: https://oeis.org/A361314
Credit: Sudharsan Rajendiran

A361314: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number which has not
appeared that shares a factor with `a(n-2) + a(n-1)` while the sum `a(n) + a(n-1)` is distinct from
all previous sums `a(i) + a(i-1)`, `i = 2..n-1`. The OEIS entry states the conjecture that the
sequence is a permutation of the positive integers; we state it as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first); `terms 0 = [2, 1]`.
`next l` is the least `m ≥ 1` not in `l` with `gcd(m, x + y) > 1` for the two newest entries `x, y`,
and with `m + x` different from `u + v` for every adjacent pair `u, v` in `l` (taken as `sInf`; such
`m` exist, e.g. large multiples of `x + y`). `a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a361314

/-- The sums of adjacent entries of a list. -/
def pastSums (l : List ℕ) : List ℕ := (l.zip l.tail).map fun q => q.1 + q.2

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 0 0 + l.getD 1 0) ∧
    m + l.getD 0 0 ∉ pastSums l}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A361314(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a361314
