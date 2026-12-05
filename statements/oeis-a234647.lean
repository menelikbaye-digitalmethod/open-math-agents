import Mathlib

/-!
# A234647: Primes of the form q(p) - 1, where p is a prime and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A234647
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A234647 (Zhi-Wei Sun, Dec 29 2013): Though the primes
in this sequence are very rare, by the conjecture in A234615 there should be infinitely many such
primes.

Conventions:
* The sequence has offset 1 (data 2, 11, 17, 37, 53, 103, 1259, 1609, 5119, 9791, 70487, 570077,
  ...).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* p is of the form q(r) - 1 when p + 1 = q(r).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a234647

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- p is a term of A234647. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p + 1 = q r

/-- The conjecture recorded in A234647. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a234647
