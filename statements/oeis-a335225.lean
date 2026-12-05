import Mathlib

/-!
# OEIS A335225: Goldbach decompositions 2n = p + q with 0 ≤ q - p < n

Source: https://oeis.org/A335225
Credit: Sudharsan Rajendiran

A335225(n) is the number of decompositions of the even number `2n` into the sum of two odd primes
`p` and `q` with `0 ≤ q - p < n`. The entry (Ya-Ping Lu) states that it appears that the Goldbach
conjecture still holds when the span of `q - p` is reduced by half, from `[0, 2n)` to `[0, n)`,
i.e. that `a(n) ≥ 1` for `n ≥ 3`. We state this stronger form of the Goldbach conjecture.

Conventions: offset 1. A decomposition is determined by its smaller part `p ≤ n` (then
`q = 2n - p ≥ p`), so `a n` counts the `p ≤ n` with `p` and `2n - p` odd primes and
`q - p = 2n - 2p < n`.
-/

namespace OMA.S_oeis_a335225

/-- A335225(n): decompositions `2n = p + q` into odd primes with `0 ≤ q - p < n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ Odd p ∧ (2 * n - p).Prime ∧ Odd (2 * n - p) ∧ 2 * n - 2 * p < n).card

/-- Conjecture: `a(n) ≥ 1` for all `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → 1 ≤ a n := by
  sorry

end OMA.S_oeis_a335225
