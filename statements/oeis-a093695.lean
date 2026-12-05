import Mathlib

/-!
# A093695: Baruchel's generating function for the one-element transitions among partitions

Source: https://oeis.org/A093695
Credit: @ivillar

Status: open conjecture (Thomas Baruchel, May 12 2018)

A093695 (offset 0): number of one-element transitions among partitions of the integer n for
unlabeled parts; data 0, 0, 2, 4, 10, 18, 34, 56, 94, 146, 228, 340, 506, 730, 1050, ...

Conjecture (T. Baruchel, May 12 2018): G.f.: 2*x^2/(x^3-x^2-x+1) * Product_{m>=1} (1/(1-x^m)).
(The entry's comments also record a(n) = 2*A000097(n-2), noted there as proved.)

Formalization notes:
* `a n` is the entry's formula a(n) = Sum_{i=1..P(n+1)} (S(i,n+1)^2 - S(i,n+1)), where the sum runs
  over the partitions of n+1 and S(i,n+1) is the number of parts in the set of parts of the i-th
  partition (the entry's example computes a(5) = 18 this way from the 11 partitions of 6). Partitions
  are Mathlib's `Nat.Partition`, and the set of parts of `p` is `p.parts.toFinset`.
* Product_{m>=1} 1/(1-x^m) is the g.f. of the partition numbers A000041 (Euler); it is written as the
  power series whose n-th coefficient is the number of partitions of n.
* Clearing the denominator x^3-x^2-x+1 (which has constant term 1), the conjectured g.f. A(x) is
  characterized by (1 - x - x^2 + x^3)*A(x) = 2*x^2*Product_{m>=1} 1/(1-x^m), stated in ℚ⟦X⟧.
-/

namespace OMA.S_oeis_a093695

open PowerSeries

/-- A093695 by the entry's formula: the sum, over the partitions `p` of `n + 1`, of `s^2 - s`,
where `s` is the number of distinct part sizes of `p`. -/
def a (n : ℕ) : ℕ :=
  ∑ p : Nat.Partition (n + 1), (p.parts.toFinset.card ^ 2 - p.parts.toFinset.card)

/-- Baruchel's conjectured generating function for A093695, with the denominator cleared. -/
theorem main : (1 - X - X ^ 2 + X ^ 3 : ℚ⟦X⟧) * mk (fun n => (a n : ℚ)) =
    2 * X ^ 2 * mk (fun n => (Fintype.card (Nat.Partition n) : ℚ)) := by
  sorry

end OMA.S_oeis_a093695
