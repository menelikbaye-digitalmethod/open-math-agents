import Mathlib

/-!
# mo-314392: integers with a fixed number of prime factors in arithmetic progression

Source: https://mathoverflow.net/questions/314392
-- Credit: @max-otc

Claim (asked as a question): given positive integers `a_0, ..., a_k`, there exists an
arithmetic progression `x, x + y, ..., x + k y` of integers such that `x + j y` has exactly
`a_j` prime factors for each `j = 0, ..., k`. For `a_0 = ... = a_k = 1` this is the
Green-Tao theorem.

Conventions: "number of prime factors" is counted with multiplicity, i.e. the length of
`Nat.primeFactorsList`, so primes have exactly one prime factor. The progression consists of
natural numbers `x` and a common difference `y > 0` (a nonconstant progression). No
coprimality condition is imposed, since the question does not demand it. `a : Fin (k + 1) → ℕ`
with every `a j` positive.
-/

namespace OMA.S_mo_314392

/-- The number of prime factors of `n`, counted with multiplicity. -/
def numPrimeFactors (n : ℕ) : ℕ := n.primeFactorsList.length

theorem main : ∀ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ j, 0 < a j) →
    ∃ x y : ℕ, 0 < y ∧ ∀ j : Fin (k + 1), numPrimeFactors (x + (j : ℕ) * y) = a j := by
  sorry

end OMA.S_mo_314392
