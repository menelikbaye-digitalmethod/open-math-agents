import Mathlib

/-!
# OEIS A185510: the primes in the natural number array A000027

Source: https://oeis.org/A185510
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence is the array of primes in the natural number array A000027, read by antidiagonals.
The natural number array (A000027 arranged by antidiagonals) has rows
`1, 2, 4, 7, 11, 16, …`, `3, 5, 8, 12, 17, 23, …`, `6, 9, 13, 18, 24, 31, …`,
`10, 14, 19, 25, 32, 40, …`, … The entry states the conjecture: every row contains infinitely many
primes.

Conventions:
* The entry of row `n ≥ 1` and column `k ≥ 1` of the natural number array is
  `T(n, k) = (n + k - 1)(n + k - 2)/2 + n` (the antidiagonal `n + k - 1` starts after
  `(n + k - 1)(n + k - 2)/2` numbers); the product of two consecutive integers is even, so the
  division is exact. E.g. `T(1, k) = k(k - 1)/2 + 1` and `T(2, 1) = 3`.
* Every row contains infinitely many primes: for each `n ≥ 1`, `T(n, k)` is prime for infinitely
  many `k ≥ 1`.
-/

namespace OMA.S_oeis_a185510

/-- The entry in row `n` and column `k` (both from `1`) of the natural number array A000027. -/
def T (n k : ℕ) : ℕ :=
  (n + k - 1) * (n + k - 2) / 2 + n

/-- The conjecture stated in the entry: every row of the natural number array contains infinitely
many primes. -/
theorem main : ∀ n : ℕ, 1 ≤ n → {k : ℕ | 1 ≤ k ∧ (T n k).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a185510
