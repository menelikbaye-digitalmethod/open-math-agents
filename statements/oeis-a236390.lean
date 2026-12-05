import Mathlib

/-!
# A236390: Positive integers m with 2^m*p(m) + 1 prime, where p(.) is the partition function (A000041).

Source: https://oeis.org/A236390
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236390 (Zhi-Wei Sun, Jan 24 2014): According to the
conjecture in A236389, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 1, 9, 11, 15, 34, 36, 43, 80, 152, 159, 168, 200, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `p`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236390

/-- p(n), the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- m is a term of A236390. -/
def T (m : ℕ) : Prop :=
  0 < m ∧ (2 ^ m * p m + 1).Prime

/-- The conjecture recorded in A236390. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a236390
