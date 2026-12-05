import Mathlib

/-!
# OEIS A036845: the minimum of the phi/sigma tug-of-war tends to infinity

Source: https://oeis.org/A036845
`a(n) = min_k T(n,k)`, where `T(n,k)` is the phi/sigma tug-of-war sequence with seed `n`:
`T(n,1) = phi(n)`, `T(n,2) = sigma(phi(n))`, ..., `T(n,k) = phi(T(n,k-1))` if `k` is odd and
`sigma(T(n,k-1))` if `k` is even. Offset 1, terms 1, 1, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 12, 4, ...
The entry states two conjectures: the sequence `{T(n,k)}` is eventually periodic for every `n`, and
`a(n) -> infinity` as `n -> infinity`. The first is the merged statement `oeis-a036840` (same
sequence `T`); this file states the second.

Conventions. As in `oeis-a036840`, `T n 0 = n` is put in front and the step from `k` to `k + 1`
applies `phi` when `k` is even and `sigma` when `k` is odd, so `T n 1 = phi n`,
`T n 2 = sigma (phi n)`, matching the source for `k ≥ 1`. `a n` is the least value of `T n k` over
`k ≥ 1` (the seed is not a term); a nonempty set of natural numbers has a least element, so this
minimum exists whether or not the first conjecture holds. `a(n) → ∞` is `Tendsto a atTop atTop`.
The definition reproduces the 75 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a036845

/-- `sigma m`: the sum of the divisors of `m`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- The phi/sigma tug-of-war sequence with seed `n`. -/
def T (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if Even k then Nat.totient (T n k) else sigma (T n k)

/-- A036845: the minimum of `T(n,k)` over `k ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {t : ℕ | ∃ k, 1 ≤ k ∧ T n k = t}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a036845
