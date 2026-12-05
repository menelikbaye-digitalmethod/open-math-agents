import Mathlib

/-!
# A321858: a(n) = Pi(12,5)(n) + Pi(12,7)(n) - Pi(12,1)(n) - Pi(12,11)(n) where Pi(a,b)(x) denotes the number of primes in the arithmetic progression a*k + b less than or equal to x.

Source: https://oeis.org/A321858
Credit: @PastaPastaPasta

`a(n)` is the number of primes `p ≤ n` with `p mod 12 ∈ {5, 7}` minus the number of primes
`p ≤ n` with `p mod 12 ∈ {1, 11}`, i.e. the number of primes `≤ n` that are odd primes that have 3 as a quadratic nonresidue minus the primes that have 3 as a quadratic residue
(Chebyshev's bias; OEIS formula: `a(n) = -Sum_{primes p<=n} Kronecker(12,p)`).

Conjecture (stated in A321858): The first 10000 terms are nonnegative. The earliest negative term is a(61463) = -1. Conjecturally infinitely many terms should be negative.

Formalization notes:
* Offset `1`: the terms are `a(n)` for `n ≥ 1`. Primes dividing 12 lie in neither class.
* `primeCountIn k S n` counts the primes `p ≤ n` with `p % k ∈ S`.
* "Infinitely many terms are negative" is `Set.Infinite {n | 1 ≤ n ∧ a n < 0}`.
-/

namespace OMA.S_oeis_a321858

/-- The number of primes `p ≤ n` with `p % k ∈ S`. -/
def primeCountIn (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p % k ∈ S)).card

/-- A321858(n). -/
def a (n : ℕ) : ℤ :=
  (primeCountIn 12 {5, 7} n : ℤ) - primeCountIn 12 {1, 11} n

/-- Conjecture: infinitely many terms of A321858 are negative. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

end OMA.S_oeis_a321858
