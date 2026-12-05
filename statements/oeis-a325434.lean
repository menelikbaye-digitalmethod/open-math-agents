import Mathlib

/-!
# OEIS A325434: row sums of A325433, and the limit conjecture a(n)/p(n) → 1/3

Source: https://oeis.org/A325434
Credit: @max-otc

Claim: a(n) is the number of partitions of n in which the least positive integer k that is not a part
has more parts greater than k than parts smaller than k. This is the row sum of A325433, taken over k = 1..n.
The conjecture is that a(n) divided by the partition number p(n) tends to 1/3 as n tends to infinity.
Conventions: a is defined by the combinatorial description (offset 1; the value at 0 is irrelevant to the limit).
The index bound k ≤ n in the existential is harmless, since k = n+1 never satisfies the part-count condition.
-/

namespace OMA.S_oeis_a325434

/-- Number of partitions of n whose least non-part k (with 1 ≤ k ≤ n) has strictly more parts
greater than k than parts smaller than k. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    ∃ k ∈ Finset.range (n + 1),
      0 < k ∧ k ∉ p.parts ∧ (∀ j ∈ Finset.range k, 0 < j → j ∈ p.parts) ∧
      Multiset.countP (fun x => x < k) p.parts < Multiset.countP (fun x => k < x) p.parts)).card

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
    Filter.atTop (nhds (1 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a325434
