import Mathlib

/-!
# A321856: Number of primes of the form 3*m + 2 <= n minus number of primes of the form 3*m + 1 <= n.

Source: https://oeis.org/A321856
Credit: @PastaPastaPasta

`a(n)` is the number of primes `p ≤ n` with `p mod 3 ∈ {2}` minus the number of primes
`p ≤ n` with `p mod 3 ∈ {1}`, i.e. the number of primes `≤ n` that are quadratic nonresidues modulo 3 minus the primes that are quadratic residues modulo 3
(Chebyshev's bias; OEIS formula: `a(n) = -Sum_{primes p<=n} Kronecker(-3,p)`).

Conjecture (stated in A321856): Conjecturally infinitely many terms are negative. The earliest negative term is a(608981813029) = -1, see A112632.

Status note: despite the OEIS wording, this is a theorem. Littlewood (1914) proved that
`pi(x;3,2) - pi(x;3,1)` changes sign infinitely often (J. E. Littlewood, *Sur la distribution des
nombres premiers*, C. R. Acad. Sci. Paris 158 (1914), 1869–1872; see also K. Ford and
S. Konyagin, *Chebyshev's conjecture and the prime number race*, arXiv:1910.08983).

Formalization notes:
* Offset `1`: the terms are `a(n)` for `n ≥ 1`. Primes dividing 3 lie in neither class.
* `primeCountIn k S n` counts the primes `p ≤ n` with `p % k ∈ S`.
* "Infinitely many terms are negative" is `Set.Infinite {n | 1 ≤ n ∧ a n < 0}`.
-/

namespace OMA.S_oeis_a321856

/-- The number of primes `p ≤ n` with `p % k ∈ S`. -/
def primeCountIn (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p % k ∈ S)).card

/-- A321856(n). -/
def a (n : ℕ) : ℤ :=
  (primeCountIn 3 {2} n : ℤ) - primeCountIn 3 {1} n

/-- Conjecture: infinitely many terms of A321856 are negative. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

end OMA.S_oeis_a321856
