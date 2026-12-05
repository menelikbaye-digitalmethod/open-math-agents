import Mathlib

/-!
# A234366: Primes of the form q(p) + 1, where p is a prime and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A234366
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A234366 (Zhi-Wei Sun, Dec 28 2013): Though the primes
in this sequence are very rare, by the conjecture in A234514 there should be infinitely many such
primes.

Conventions:
* The sequence has offset 1 (data 2, 3, 13, 19, 257, 761, 2591, 32993, 70489, 173683, 570079,
  3725411, ...).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a234366

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- p is a term of A234366. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p = q r + 1

/-- The conjecture recorded in A234366. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a234366
