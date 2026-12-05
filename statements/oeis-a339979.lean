import Mathlib

/-!
# A339979: Coreful Zumkeller numbers: numbers whose set of coreful divisors can be partitioned into two disjoint sets of equal sum.

Source: https://oeis.org/A339979
Credit: @sobrien032

Ivan N. Ianakiev, June 1, 2026 (OEIS revision 27):
"Proposition: If k is a term, then so is 2*k. Conjecture: The present sequence coincides with the coreful half-Zumkeller numbers; i.e., the numbers whose set of proper coreful divisors can be partitioned into two disjoint sets of equal sum."

For a positive integer `k`, a coreful divisor is a positive divisor with the same set of
distinct prime factors as `k`. This is equivalent to equality of radicals, the largest
squarefree divisors. A proper coreful divisor also differs from `k`.

A partition into two parts means two nonempty disjoint subsets with union the given divisor
set. In particular, the empty set of proper coreful divisors of a squarefree integer
(including 1) has no such partition.

The OEIS offset is `1,1`. The increasing list starts at index 1, and its first term
`a(1) = 36` is already greater than 1 in absolute value. Both claims concern membership,
so `k` ranges over positive integers and carries no sequence index.
Membership is given by the partition condition for all coreful divisors. The conjectured
coincidence is an equivalence with the corresponding condition for the proper coreful divisors.
-/

namespace OMA.S_oeis_a339979

/-- The positive divisors of `k` with the same distinct prime factors as `k`. -/
def corefulDivisors (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d ↦ d.primeFactors = k.primeFactors)

/-- The proper positive divisors of `k` with the same distinct prime factors as `k`. -/
def properCorefulDivisors (k : ℕ) : Finset ℕ :=
  k.properDivisors.filter (fun d ↦ d.primeFactors = k.primeFactors)

/-- Two nonempty disjoint parts covering the set, with equal sums of their elements. -/
def HasEqualSumPartition (s : Finset ℕ) : Prop :=
  ∃ a b : Finset ℕ, a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ a ∪ b = s ∧
    ∑ d ∈ a, d = ∑ d ∈ b, d

/-- Membership in A339979, the coreful Zumkeller numbers. -/
def IsCorefulZumkeller (k : ℕ) : Prop :=
  HasEqualSumPartition (corefulDivisors k)

/-- The coreful half-Zumkeller condition uses the proper coreful divisors. -/
def IsCorefulHalfZumkeller (k : ℕ) : Prop :=
  HasEqualSumPartition (properCorefulDivisors k)

/-- The doubling proposition and the conjectured coincidence of the two sequences. -/
theorem main :
    (∀ k : ℕ, 0 < k → IsCorefulZumkeller k → IsCorefulZumkeller (2 * k)) ∧
    (∀ k : ℕ, 0 < k → (IsCorefulZumkeller k ↔ IsCorefulHalfZumkeller k)) := by
  sorry

end OMA.S_oeis_a339979
