import Mathlib

/-!
# A235344: Numbers m with m - 1, m + 1 and q(m) + 1 all prime, where q(.) is the strict partition function (A000009).

Source: https://oeis.org/A235344
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235344 (Zhi-Wei Sun, Jan 06 2014): By part (i) of the
conjecture in A235343, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 4, 6, 18, 42, 72, 102, 270, 282, 312, 618, 1032, 1062, ...).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* For m = 0 the truncated m - 1 is 0, which is not prime.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a235344

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- m is a term of A235344. -/
def T (m : ℕ) : Prop :=
  (m - 1).Prime ∧ (m + 1).Prime ∧ (q m + 1).Prime

/-- The conjecture recorded in A235344. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a235344
