import Mathlib

/-!
# OEIS A117215: divisors of x^n - 1 of maximal height

Source: https://oeis.org/A117215
Credit: Sudharsan Rajendiran

A117215(n) is the number of divisors of `x^n - 1` having the maximal height A114536(n), where the
height of a polynomial is the largest absolute value of its coefficients. Following the
Mathematica program of the entry, the divisors are the products of the cyclotomic polynomials
`Φ_d` over the subsets of the divisors `d` of `n` (one monic divisor for each subset), and a(n) counts
the subsets whose product has maximal height.

The entry (T. D. Noe) conjectures: if `n` is odd and squarefree, then a(n) = 1. Read literally this
fails for `n = 1` (a(1) = 2) and for odd primes (a(p) = 4, as the same comment notes), so we state it for
odd squarefree `n` with at least two distinct prime factors, consistent with the comment's own
example a(pq) = 1 and with all listed data. The second conjecture of the comment (a(n) = 2 when `n/2^k`
is odd and squarefree, `k > 0`) is contradicted by the data (a(24) = 20), so it is not stated.

Conventions: `height P` is the supremum of `natAbs` of the coefficients of `P : ℤ[X]` over its
support; subsets of divisors are `n.divisors.powerset`.
-/

namespace OMA.S_oeis_a117215

/-- The height of an integer polynomial: the largest absolute value of a coefficient. -/
noncomputable def height (P : Polynomial ℤ) : ℕ :=
  P.support.sup fun i => (P.coeff i).natAbs

/-- The height of the divisor of `x^n - 1` given by a subset `s` of the divisors of `n`. -/
noncomputable def divHeight (s : Finset ℕ) : ℕ :=
  height (∏ d ∈ s, Polynomial.cyclotomic d ℤ)

/-- A117215(n): the number of subsets of the divisors of `n` whose product of cyclotomic
polynomials has maximal height among all such products. -/
noncomputable def a (n : ℕ) : ℕ :=
  (n.divisors.powerset.filter fun s =>
    divHeight s = n.divisors.powerset.sup divHeight).card

theorem main :
    ∀ n : ℕ, Odd n → Squarefree n → 2 ≤ n.primeFactors.card → a n = 1 := by
  sorry

end OMA.S_oeis_a117215
