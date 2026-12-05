import Mathlib

/-!
# OEIS A362450: Gilbreath array of tau

Source: https://oeis.org/A362450
Credit: Sudharsan Rajendiran

A362450 is the array whose leading row lists `tau(i)`, `i ≥ 1` (A000005), and whose following
rows give the absolute values of the differences of the previous row: `T(1,k) = tau(k)`,
`T(n,k) = |T(n-1,k+1) - T(n-1,k)|` for `n ≥ 2`. Wayman Eduardo Luy and Robert G. Wilson v
conjectured (see A361897) that the leading terms in the array are always 0 or 1. We state this
conjecture.

Conventions: rows and columns are 0-indexed here: `T 0 k = tau(k + 1)` and
`T (n + 1) k = |T n (k + 1) - T n k|` (computed with `Int.natAbs`). The leading terms are `T n 0`;
the claim is `T n 0 ≤ 1` for all `n` (the first one is `T 0 0 = tau(1) = 1`).
-/

namespace OMA.S_oeis_a362450

/-- The array A362450 (0-indexed rows and columns). -/
def T : ℕ → ℕ → ℕ
  | 0, k => (Nat.divisors (k + 1)).card
  | n + 1, k => Int.natAbs ((T n (k + 1) : ℤ) - T n k)

theorem main : ∀ n : ℕ, T n 0 ≤ 1 := by
  sorry

end OMA.S_oeis_a362450
