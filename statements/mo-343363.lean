import Mathlib

/-!
# A conjecture on aliquot sums of Stirling numbers of the second kind

With `s(N) = σ(N) - N` the aliquot sum and `(x)_n = x (x+1) ⋯ (x+n-1)` the rising Pochhammer
symbol, the question conjectures that the only solution in positive integers `(n, m)` of
`s(S(2n, n)) = (m)_m` is the trivial one `(n, m) = (2, 1)` (here `S(a, b)` is the Stirling number
of the second kind).

This statement formalizes only a finite check of the conjecture: for all `1 ≤ n ≤ 5` and
`1 ≤ m ≤ 30`, `s(S(2n, n)) = (m)_m` holds only for `(n, m) = (2, 1)`. The full conjecture
(all `n`, all `m`) and the question whether there are finitely many solutions are not formalized.

Source: https://mathoverflow.net/questions/343363

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_343363

/-- The aliquot sum `s(N) = σ(N) - N` (sum of the proper divisors of `N`). -/
def aliquot (N : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors N, d

/-- Sanity control: `S(4,2) = 7` and `s(7) = 1 = (1)_1`, the trivial solution. -/
example : aliquot (Nat.stirlingSecond 4 2) = Nat.ascFactorial 1 1 := by decide +kernel

theorem main : ∀ n ∈ Finset.Icc 1 5, ∀ m ∈ Finset.Icc 1 30,
    aliquot (Nat.stirlingSecond (2 * n) n) = Nat.ascFactorial m m → (n = 2 ∧ m = 1) := by
  sorry

end OMA.S_mo_343363
