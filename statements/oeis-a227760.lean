import Mathlib

/-!
# OEIS A227760: numbers n with sigma(sigma(n)) - sigma(n) - n > 0

Source: https://oeis.org/A227760
Credit: Sudharsan Rajendiran

A227760 lists the numbers `n` such that `A227758(n) = sigma(sigma(n)) - sigma(n) - n > 0`, where
`sigma` is the sum of divisors. The entry conjectures that the sequence is the complement of the
union of A000668 (Mersenne primes) and A227759 (numbers `n` with `sigma(sigma(n)) - sigma(n) - n < 0`).
Since the three sets A227760, A227759, A000668 are pairwise disjoint (for a Mersenne prime
`n = 2^p - 1` one has `sigma(sigma(n)) = 2^(p+1) - 1 = sigma(n) + n`), the conjecture says exactly:
for every positive integer `n`, `sigma(sigma(n)) - sigma(n) - n = 0` if and only if `n` is a
Mersenne prime. This is what we state.

Conventions: the difference is computed in `ℤ`; `sigma` is `ArithmeticFunction.sigma 1`; a
Mersenne prime is a prime of the form `2^k - 1`.
-/

namespace OMA.S_oeis_a227760

/-- A227758(n) = sigma(sigma(n)) - sigma(n) - n, as an integer. -/
def f (n : ℕ) : ℤ :=
  (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) : ℤ) -
    (ArithmeticFunction.sigma 1 n : ℤ) - (n : ℤ)

theorem main : ∀ n : ℕ, 0 < n → (f n = 0 ↔ (n.Prime ∧ ∃ k : ℕ, n = 2 ^ k - 1)) := by
  sorry

end OMA.S_oeis_a227760
