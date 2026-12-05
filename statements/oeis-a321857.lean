import Mathlib

/-!
# A321857: a(n) = Pi(5,2)(n) + Pi(5,3)(n) - Pi(5,1)(n) - Pi(5,4)(n) where Pi(a,b)(x) denotes the number of primes in the arithmetic progression a*k + b less than or equal to x.

Source: https://oeis.org/A321857
Credit: @PastaPastaPasta

`a(n)` is the number of primes `p ≤ n` with `p mod 5 ∈ {2, 3}` minus the number of primes
`p ≤ n` with `p mod 5 ∈ {1, 4}`, i.e. the number of primes `≤ n` that are quadratic nonresidues modulo 5 minus the primes that are quadratic residues modulo 5
(Chebyshev's bias; OEIS formula: `a(n) = -Sum_{primes p<=n} Kronecker(5,p)`).

Conjecture (stated in A321857): a(n) is positive for 2 <= n <= 10000, but conjecturally infinitely many terms should be negative. (The first negative term occurs at a(2082927221) = -1.)

Formalization notes:
* Offset `1`: the terms are `a(n)` for `n ≥ 1`. Primes dividing 5 lie in neither class.
* `primeCountIn k S n` counts the primes `p ≤ n` with `p % k ∈ S`.
* "Infinitely many terms are negative" is `Set.Infinite {n | 1 ≤ n ∧ a n < 0}`.
-/

namespace OMA.S_oeis_a321857

/-- The number of primes `p ≤ n` with `p % k ∈ S`. -/
def primeCountIn (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p % k ∈ S)).card

/-- A321857(n). -/
def a (n : ℕ) : ℤ :=
  (primeCountIn 5 {2, 3} n : ℤ) - primeCountIn 5 {1, 4} n

/-- Conjecture: infinitely many terms of A321857 are negative. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

end OMA.S_oeis_a321857
