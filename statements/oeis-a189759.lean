import Mathlib

/-!
# A189759: numbers pqr such that pq + pr + qr is prime, where p, q, and r are primes

Source: https://oeis.org/A189759
Credit: @jarrettbranch

A189759 lists the numbers `p*q*r` with `p, q, r` primes such that `p*q + p*r + q*r` is prime:
`30, 42, 66, 70, 78, 105, ...`. The primes of the form `p*q + p*r + q*r` are A087054. The entry
records: *As mentioned by Ufnarovski and Ahlander, if pq+pr+qr is prime, then the arithmetic
derivative (A003415) of pqr is that prime. They conjecture that this sequence and A087054 are
infinite.*

Conventions:
* `main` is the conjunction of the two conjectures: A189759 is infinite and A087054 is infinite.
* As in the definition, the primes `p, q, r` are not required to be distinct. (The entry notes that
  primality of `p*q + p*r + q*r` forces them to be distinct.)
-/

namespace OMA.S_oeis_a189759

/-- The terms of A189759: products `p*q*r` of primes with `p*q + p*r + q*r` prime. -/
def terms : Set ℕ :=
  {n | ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p * q * r ∧ (p * q + p * r + q * r).Prime}

/-- The terms of A087054: primes of the form `p*q + p*r + q*r` with `p, q, r` primes. -/
def primeValues : Set ℕ :=
  {m | m.Prime ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ m = p * q + p * r + q * r}

/-- Conjecture of Ufnarovski and Ahlander (OEIS A189759): A189759 and A087054 are both
infinite. -/
theorem main : terms.Infinite ∧ primeValues.Infinite := by
  sorry

end OMA.S_oeis_a189759
