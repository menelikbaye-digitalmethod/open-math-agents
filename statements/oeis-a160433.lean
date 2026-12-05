import Mathlib

/-!
# OEIS A160433: least k such that (k-th prime after n!+1) - n! is not prime

Source: https://oeis.org/A160433
Credit: Sudharsan Rajendiran

A160433(n) is the least number `k` such that (the `k`-th prime after `n! + 1`) minus `n!` is not a
prime. The entry asks: is `a(n) ≥ 2` for all `n ≥ 0` and `a(n) ≥ 3` for all `n ≥ 2` (a rephrasing of
the conjectures from A037153 and A087202)? Is it true that for every `m` there is an `N` such that
`a(n) > m` for all `n > N`? It adds that there even seems to be the estimate
`a(n) > log(n+1) * sqrt(n+1) / 2`. The entry suggests an affirmative answer to each question; we state
all three claims (with the affirmative answers) as a conjunction. The second question is
`Filter.Tendsto a Filter.atTop Filter.atTop`.

Conventions: the primes after `n! + 1` are the primes `p > n! + 1` (as in the example
`a(3) = 7`: the primes following `3! + 1 = 7` are `11, 13, 17, ...`); the `k`-th of them (`k ≥ 1`)
is `Nat.nth (fun p => p.Prime ∧ Nat.factorial n + 1 < p) (k - 1)`. Offset 0; `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a160433

/-- The `k`-th prime (`k ≥ 1`) greater than `n! + 1`. -/
noncomputable def primeAfter (n k : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ Nat.factorial n + 1 < p) (k - 1)

/-- A160433(n): the least `k ≥ 1` such that `primeAfter n k - n!` is not prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime}

theorem main :
    ((∀ n : ℕ, 2 ≤ a n) ∧ (∀ n : ℕ, 2 ≤ n → 3 ≤ a n)) ∧
      Filter.Tendsto a Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)) := by
  sorry

end OMA.S_oeis_a160433
