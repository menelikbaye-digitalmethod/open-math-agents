import Mathlib

/-!
# A236414: Primes of the form p(m)^2 + q(m)^2 with m > 0, where p(.) is the partition function (A000041) and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A236414
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236414 (Zhi-Wei Sun, Jan 24 2014): According to the
conjecture in A236412, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 5, 13, 29, 137, 89653, 2495509, 468737369, 5654578481,
  10952004689145437, 4227750418844538601, 16877624537532512753869, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236414

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- p is a term of A236414. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, 0 < m ∧ p = pt m ^ 2 + q m ^ 2

/-- The conjecture recorded in A236414. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a236414
