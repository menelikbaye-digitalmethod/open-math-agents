import Mathlib

/-!
# A248516: n^2+1 divided by its largest prime factor.

Source: https://oeis.org/A248516
Credit: @trnorga

A248516(`n`) is `(n ^ 2 + 1)` divided by its largest prime factor, i.e. A002522(`n`) / A014442(`n`)
(offset 1): 1, 1, 2, 1, 2, 1, 10, 5, 2, 1, 2, 5, 10, 1, 2, 1, 10, 25, 2, 1, 26, 5, 10, 1, ...

Conjecture in the entry (Michel Lagneau, Jun 18 2015): the Fibonacci numbers occurring in the
sequence are 1, 2, 5, 13, 34, 89, 233, 377, 610, 1597, 4181, 10946, 28657, 75025, 121393,
196418, ... including all of A001519. Only the sharp content of that sentence is stated here:
every term of A001519 occurs in the sequence. A001519 is the odd-indexed bisection of the
Fibonacci numbers, 1, 1, 2, 5, 13, 34, 89, 233, 610, 1597, 4181, ... (it satisfies
`A001519 n = fib (2 * n - 1)` for `n >= 1`), so as a set of values it is exactly
`{fib (2 * k + 1) : k >= 0}` with `fib 0 = 0`, `fib 1 = 1`.

Out of band, `fib (2 * k + 1)` was located in the sequence for every `k <= 13` and for `k = 15` and
`k = 16` (e.g. `a 1 = 1`, `a 3 = 2`, `a 8 = 5`, `a 34 = 13`, `a 55 = 34`, `a 144 = 89`,
`a 610 = 233`, `a 12166 = 1597`, `a 46368 = 75025`); the occurrences of larger terms are beyond
the range searched and are not evidence against the statement.
-/

namespace OMA.S_oeis_a248516

/-- A248516 at `n`: `n ^ 2 + 1` divided by its largest prime factor
(`0` when `n = 0`, which is not a value of the sequence; the sequence starts at `n = 1`). -/
def a (n : ℕ) : ℕ := (n ^ 2 + 1) / ((n ^ 2 + 1).primeFactors.sup id)

theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = Nat.fib (2 * k + 1) := by
  sorry

end OMA.S_oeis_a248516
