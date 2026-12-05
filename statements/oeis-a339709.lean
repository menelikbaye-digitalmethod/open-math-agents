import Mathlib

/-!
# A339709: least even number with exactly `n` decompositions as odd prime + semiprime

Source: https://oeis.org/A339709
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A339709(n) (offset 0) is the least even number that has exactly `n` decompositions as the sum
of an odd prime and a semiprime, or 0 if there is no such number:
2, 12, 20, 26, 28, 44, 38, 52, 76, 80, 62, 92. For instance `a(4) = 28` because
`28 = 3+25 = 7+21 = 13+15 = 19+9`.

Conjecture (OEIS comment): `a(12) = 0`, but `a(n) > 0` for all other `n`. In other words, no
even number has exactly 12 such decompositions, and every other count `n` is attained.

Formalization notes:
* A decomposition of `N` is an odd prime `p < N` such that `N - p` is a semiprime (a product
  of two primes, equal or not, i.e. `Ω(N - p) = 2`); `dec N` counts them. With this count the
  least even numbers with 0, 1, ..., 11 decompositions are exactly the listed terms.
* The even numbers are the `2k` with `k >= 1`.
-/

namespace OMA.S_oeis_a339709

/-- The number of odd primes `p < N` such that `N - p` is a semiprime. -/
def dec (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p : ℕ =>
    p.Prime ∧ p ≠ 2 ∧ ArithmeticFunction.cardFactors (N - p) = 2).card

/-- No even number has exactly 12 decompositions, and every other count is attained. -/
theorem main :
    (∀ k : ℕ, 0 < k → dec (2 * k) ≠ 12) ∧
      ∀ n : ℕ, n ≠ 12 → ∃ k : ℕ, 0 < k ∧ dec (2 * k) = n := by
  sorry

end OMA.S_oeis_a339709
