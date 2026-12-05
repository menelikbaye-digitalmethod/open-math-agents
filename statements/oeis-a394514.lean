import Mathlib

/-!
# OEIS A394514: greatest unused number below a(n-2) sharing a factor with a(n-1)

Source: https://oeis.org/A394514
Credit: Sudharsan Rajendiran

A394514: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the greatest unused number less than
`a(n-2)` that shares a factor with `a(n-1)`, else, if no such number exists, `a(n)` is the smallest
unused number greater than `a(n-2)` that shares a factor with `a(n-1)`. The OEIS entry conjectures
that the sequence is a permutation of the positive numbers. (The reported fixed points in the first
`10^6` terms are a computational observation and are not stated.)

Conventions: numbers are positive integers and sharing a factor means `gcd > 1`. The first case uses
`Nat.findGreatest` over `m ≤ a(n-2) - 1` with the condition `0 < m`, so it returns `0` exactly when
no such number exists, in which case the second case applies. `terms k` is the list of the first
`k + 2` terms, newest first, and `a n` (offset 1) reads term `n` from it. The permutation conjecture
is `Set.BijOn a` from the indices `n ≥ 1` onto the positive integers. The definitions reproduce the
listed data (checked numerically for 80 terms).
-/

namespace OMA.S_oeis_a394514

/-- The next term after the terms `L` (newest first), with `p = a(n-2) = L[1]` and
`q = a(n-1) = L[0]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let q := L.getD 0 0
  let p := L.getD 1 0
  let g := Nat.findGreatest (fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m q) (p - 1)
  if g ≠ 0 then g else sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394514(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a394514
