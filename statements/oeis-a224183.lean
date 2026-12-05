import Mathlib

/-!
# OEIS A224183: Collatz (3x+1) trajectories of the negative integers reach a cycle

Source: https://oeis.org/A224183
Credit: Sudharsan Rajendiran

A224183(n) is the number of halving and tripling steps for the trajectory of `-n` under the
Collatz map (`m ↦ m/2` if `m` is even, `m ↦ 3m + 1` if `m` is odd) to reach the last number of
its cycle. The entry asks whether, starting from any `n = -1, -2, -3, ...`, one always reaches a
cycle, and states the conjecture that the answer is yes (so that the sequence is well defined).

Conventions: the map is `collatz : ℤ → ℤ`; for even `m`, `m / 2` is exact integer division.
Reaching a cycle is stated as eventual periodicity of the trajectory: there are `N` and a period
`p > 0` with `collatz^[m + p] n = collatz^[m] n` for all `m ≥ N`.
-/

namespace OMA.S_oeis_a224183

/-- The Collatz map on the integers. -/
def collatz (m : ℤ) : ℤ := if Even m then m / 2 else 3 * m + 1

theorem main :
    ∀ n : ℤ, n < 0 → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, collatz^[m + p] n = collatz^[m] n := by
  sorry

end OMA.S_oeis_a224183
