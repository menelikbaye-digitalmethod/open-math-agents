import Mathlib

/-!
# OEIS A341037: remainders of concat(a(n), a(n+1)) mod (a(n) + a(n+1)) rebuild the sequence

Source: https://oeis.org/A341037
Credit: Sudharsan Rajendiran

A341037 is the lexicographically earliest sequence of distinct positive terms such that the
remainder of `concat(a(n), a(n+1))` upon division by `a(n) + a(n+1)` is `a(n)` for every `n`
(so the successive remainders rebuild the sequence). The entry conjectures that the sequence is a
permutation of the positive integers. The terms are distinct by construction, so we state that
every positive integer occurs.

Conventions (following the Mathematica program of the entry): `a(1) = 1`, and `a(n+1)` is the
least positive `k` not among `a(1), ..., a(n)` with `concat(a(n), k) mod (a(n) + k) = a(n)`, where
`concat(x, k) = x * 10^(number of decimal digits of k) + k`. The terms are built as a list `terms N`
of the first `N + 1` terms (if no such `k` existed, `sInf` would give the junk value `0`; the entry and its program presuppose that one always exists).
-/

namespace OMA.S_oeis_a341037

/-- Decimal concatenation of `x` and `k`. -/
def concat (x k : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 k).length + k

/-- The next term after the list `L` of earlier terms (whose last term is `x`). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k | 1 ≤ k ∧ k ∉ L ∧ concat (L.getLastD 0) k % (L.getLastD 0 + k) = L.getLastD 0}

/-- `terms N` is the list of the first `N + 1` terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | N + 1 => terms N ++ [next (terms N)]

/-- A341037(n) for `n ≥ 1` (offset 1); `a 0` is a placeholder. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a341037
