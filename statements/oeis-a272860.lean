import Mathlib

/-!
# A272860: Sums of two primes (in increasing order) when equal to the product of their prime-counting functions.

Source: https://oeis.org/A272860
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A272860 (Giuseppe Coppoletta, Jun 19 2016): Conjecture:
the sequence is infinite and each term has only one decomposition into a sum of suitable primes
p,q.

Conventions:
* The sequence has offset 1 (data 12, 18, 24, 96, 116, 120, 984, 990, 996, 8408, 23616, 23742,
  ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* `D n p q` says that p <= q are primes with n = p + q = pi(p)*pi(q); the terms are the n with
  such a pair.
* `Each term has only one decomposition` says that for every n there is at most one pair of primes
  p <= q with the stated property (predicate `D n p q`).
-/

namespace OMA.S_oeis_a272860

/-- p <= q are primes giving a decomposition of n as in the name of A272860. -/
def D (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧ Nat.primeCounting p * Nat.primeCounting q = n

/-- The conjecture recorded in A272860. -/
theorem main : Set.Infinite {n : ℕ | ∃ p q : ℕ, D n p q} ∧
    ∀ n p q p' q' : ℕ, D n p q → D n p' q' → p = p' ∧ q = q' := by
  sorry

end OMA.S_oeis_a272860
