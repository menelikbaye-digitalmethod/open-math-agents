import Mathlib

/-!
# OEIS A202275: A074753(n) - A202276(n)

Source: https://oeis.org/A202275
Credit: Sudharsan Rajendiran

A202275(n) (offset 1) is the difference between A074753(n), the number of positive integers `k`
with `sigma(k) ≤ n`, and A202276(n), the number of positive integers `k ≤ n` such that
`sigma(x) = k` has no solution. The OEIS entry conjectures: the maximum value of `a(n)` is `15`,
attained exactly for `n = 195, 403, 434`; and `a(n) < 0` for all `n ≥ 687`.

Conventions: `sigma = ArithmeticFunction.sigma 1`. Since `sigma(k) ≥ k`, the `k` with
`sigma(k) ≤ n` all lie in `[1, n]`, and a solution `x` of `sigma(x) = k` must satisfy
`1 ≤ x ≤ k`, so both counts are taken over finite ranges. The maximum statement is the conjunction
of `a(n) ≤ 15` for all `n ≥ 1` and `{n ≥ 1 | a(n) = 15} = {195, 403, 434}`.
-/

namespace OMA.S_oeis_a202275

open ArithmeticFunction

/-- A074753(n): the number of positive integers `k` with `sigma(k) ≤ n` (all such `k` are `≤ n`). -/
def countSigmaLe (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => sigma 1 k ≤ n).card

/-- A202276(n): the number of `k ∈ [1, n]` that are not a value of `sigma` (a preimage `x` of `k`
would satisfy `1 ≤ x ≤ k`). -/
def countNonSigma (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => k ∉ (Finset.Icc 1 k).image fun x => sigma 1 x).card

/-- A202275(n) = A074753(n) - A202276(n). -/
def a (n : ℕ) : ℤ := (countSigmaLe n : ℤ) - countNonSigma n

theorem main :
    (∀ n ≥ 1, a n ≤ 15) ∧ {n : ℕ | 1 ≤ n ∧ a n = 15} = {195, 403, 434} ∧
      ∀ n ≥ 687, a n < 0 := by
  sorry

end OMA.S_oeis_a202275
