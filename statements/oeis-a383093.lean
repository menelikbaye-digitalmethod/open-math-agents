import Mathlib

/-!
# A383093: Number of integer partitions of n that can be partitioned into constant blocks with a
common sum.

Source: https://oeis.org/A383093
Credit: @xor2k

Conjecture (Gus Wiseman, Apr 22 2025, in the formula section of A383093):
  We have Sum_{d|n} a(d) = A323774(n), so this is the Moebius transform of A323774.

A323774: Number of multiset partitions, whose parts are constant and all have the same sum, of
integer partitions of n.

Conventions.
* An integer partition of n is a `Nat.Partition n` (its parts form a multiset of positive
  integers summing to n).
* A multiset partition of a multiset M is a multiset P of multisets with P.sum = M; it is into
  constant blocks if every block is nonempty and consists of copies of a single value; the blocks
  have a common sum if any two blocks have the same sum.
* a(n) counts the partitions of n that admit such a multiset partition. A323774(n) counts the
  pairs (p, P) with p a partition of n and P a multiset partition of p into constant blocks with a
  common sum. Both are defined by their own names, not by any formula.
* The sentence is stated for n ≥ 1 (the divisors of n); the Moebius-transform remark is the same
  statement read backwards and adds nothing.

Numerical check: a Python copy of these definitions (brute force over all multiset partitions) gives
1, 1, 2, 2, 4, 2, 7, 2, 9, 5, 9, 2, 23 for a(0..12) and 1, 1, 3, 3, 7, 3, 12, 3, 16, 8, 14, 3, 39
for A323774(0..12); a faster equivalent check of the definitions gives a(0..49) and
A323774(0..44); compared with DATA: identical for all these terms.
-/

namespace OMA.S_oeis_a383093

/-- Every block is nonempty and constant (copies of a single value). -/
def ConstBlocks (P : Multiset (Multiset ℕ)) : Prop :=
  ∀ b ∈ P, b ≠ 0 ∧ ∃ v, b = Multiset.replicate (Multiset.card b) v

/-- All blocks have the same sum. -/
def CommonSum (P : Multiset (Multiset ℕ)) : Prop :=
  ∀ b ∈ P, ∀ c ∈ P, b.sum = c.sum

/-- A383093(n): partitions of n that can be partitioned into constant blocks with a common sum. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun p : Nat.Partition n =>
    ∃ P : Multiset (Multiset ℕ), P.sum = p.parts ∧ ConstBlocks P ∧ CommonSum P)).card

/-- A323774(n): multiset partitions, whose parts are constant and all have the same sum, of
integer partitions of n (pairs of a partition of n and such a multiset partition of it). -/
noncomputable def A323774 (n : ℕ) : ℕ :=
  Set.ncard {x : Nat.Partition n × Multiset (Multiset ℕ) |
    x.2.sum = x.1.parts ∧ ConstBlocks x.2 ∧ CommonSum x.2}

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, a d = A323774 n := by
  sorry

end OMA.S_oeis_a383093
