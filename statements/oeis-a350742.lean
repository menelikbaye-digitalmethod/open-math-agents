import Mathlib

/-!
# OEIS A350742: Sisyphus with squares

Source: https://oeis.org/A350742
Credit: Sudharsan Rajendiran

A350742: `a(1) = 1`; thereafter, if `a(n-1)` is even, `a(n) = a(n-1)/2`; otherwise
`a(n) = a(n-1) + k^2`, where `k^2` is the smallest square (starting from 1) that has not yet been
added. Allan C. Wechsler first expected every integer to appear, but then (following Keith F. Lynch
and Gareth McCaughan) became convinced that the sequence eventually permanently exceeds any given
value. We state this final conjecture: `a(n) → ∞`, i.e. for every bound `M` there is `N` with
`a(n) > M` for all `n ≥ N`.

Conventions: the state `(v, k)` holds the current term `v` and the number `k` of squares already
added, so the odd rule adds `(k+1)^2`; `a(n)` is the first component after `n - 1` steps from
`(1, 0)` (offset 1). This reproduces the listed terms (checked numerically).
-/

namespace OMA.S_oeis_a350742

/-- One step of the rule on the state (current term, number of squares already added). -/
def step (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 % 2 = 0 then (s.1 / 2, s.2) else (s.1 + (s.2 + 1) ^ 2, s.2 + 1)

/-- A350742(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (step^[n - 1] (1, 0)).1

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a350742
