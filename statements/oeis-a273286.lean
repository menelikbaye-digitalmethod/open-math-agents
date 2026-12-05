import Mathlib

/-!
# A273286: Positive integers n such that n=p+q for some primes p,q with pi(p)*pi(q) = sigma(n).

Source: https://oeis.org/A273286
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A273286 (Giuseppe Coppoletta, Jun 20 2016): Conjecture:
the sequence is infinite and each term has only one decomposition into a sum of suitable primes
p,q.

Conventions:
* The sequence has offset 1 (data 92, 130, 132, 136, 154, 270, 286, 384, 398, 456, 546, 608, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* `D n p q` says that p <= q are primes with n = p + q and pi(p)*pi(q) = sigma(n), where sigma(n)
  is the sum of the divisors of n; the terms are the n with such a pair.
* `Each term has only one decomposition` says that for every n there is at most one pair of primes
  p <= q with the stated property (predicate `D n p q`).
-/

namespace OMA.S_oeis_a273286

/-- p <= q are primes giving a decomposition of n as in the name of A273286. -/
def D (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧ Nat.primeCounting p * Nat.primeCounting q = ∑ d ∈ n.divisors, d

/-- The conjecture recorded in A273286. -/
theorem main : Set.Infinite {n : ℕ | ∃ p q : ℕ, D n p q} ∧
    ∀ n p q p' q' : ℕ, D n p q → D n p' q' → p = p' ∧ q = q' := by
  sorry

end OMA.S_oeis_a273286
