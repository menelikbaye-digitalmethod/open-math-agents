import Mathlib

/-!
# A321859: Number of primes congruent to 3, 5, 6 modulo 7 and <= n minus number of primes congruent to 1, 2, 4 modulo 7 and <= n.

Source: https://oeis.org/A321859
Credit: @PastaPastaPasta

`a(n)` is the number of primes `p ≤ n` with `p mod 7 ∈ {3, 5, 6}` minus the number of primes
`p ≤ n` with `p mod 7 ∈ {1, 2, 4}`, i.e. the number of primes `≤ n` that are quadratic nonresidues modulo 7 minus the primes that are quadratic residues modulo 7
(Chebyshev's bias; OEIS formula: `a(n) = -Sum_{primes p<=n} Kronecker(-7,p)`).

Conjecture (stated in A321859): The first 10000 terms (except for a(2)) are nonnegative. The earliest negative term (besides a(2)) is a(48673) = -1. Conjecturally infinitely many terms should be negative.

Formalization notes:
* Offset `1`: the terms are `a(n)` for `n ≥ 1`. Primes dividing 7 lie in neither class.
* `primeCountIn k S n` counts the primes `p ≤ n` with `p % k ∈ S`.
* "Infinitely many terms are negative" is `Set.Infinite {n | 1 ≤ n ∧ a n < 0}`.
-/

namespace OMA.S_oeis_a321859

/-- The number of primes `p ≤ n` with `p % k ∈ S`. -/
def primeCountIn (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p % k ∈ S)).card

/-- A321859(n). -/
def a (n : ℕ) : ℤ :=
  (primeCountIn 7 {3, 5, 6} n : ℤ) - primeCountIn 7 {1, 2, 4} n

/-- Conjecture: infinitely many terms of A321859 are negative. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

end OMA.S_oeis_a321859
