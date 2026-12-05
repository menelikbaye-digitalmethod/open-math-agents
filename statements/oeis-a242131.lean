import Mathlib

/-!
# A242131: smallest `k` such that `(2*k*3^n-1)*2*k*3^n+1` is prime, `k` not divisible by 3

Source: https://oeis.org/A242131
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A242131(n) (offset 1) is the smallest `k` such that `(2*k*3^n-1)*2*k*3^n+1` is prime, with `k`
not divisible by 3: 1, 1, 4, 1, 5, 7, 7, 8, 4, 1, 14, 7, 13, 5, 11, 22, ...

Conjectures (OEIS comment): the ratio `a(n)/n` is always `< 10`, and `sum(a(n)/n)/N` for
`n = 1` to `N` tends to 1 as `N` tends to infinity.

Formalization notes:
* `a n` is the least positive `k` (`sInf`) not divisible by 3 for which the number is prime.
* The statement is the conjunction of the two conjectures: `a(n) < 10 n` for all `n >= 1`,
  and the mean of `a(n)/n` over `1 <= n <= N` tends to 1. (Over the 68 listed terms the
  largest ratio is about 5.24 and the mean is about 1.07.)
-/

namespace OMA.S_oeis_a242131

/-- A242131(n): the least `k > 0`, not divisible by 3, with `(2k3^n - 1) 2k3^n + 1` prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧ ((2 * k * 3 ^ n - 1) * (2 * k * 3 ^ n) + 1).Prime}

/-- `a(n) < 10 n` for all `n ≥ 1`, and the mean of `a(n)/n` tends to 1. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n < 10 * n) ∧
      Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / (n : ℝ)) / (N : ℝ))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a242131
