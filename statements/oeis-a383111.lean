import Mathlib

/-!
# A383111: Number of integer partitions of n having more than one permutation with all distinct run-lengths.

Source: https://oeis.org/A383111
Credit: @xor2k

Alper Ferudun (Jul 22 2026), in the comments and formula section of A383111:
  For n >= 1, a(n) = A239455(n) - A000005(n).

Only this identity is stated. The comment also derives on the way that a partition is
Look-and-Say iff it has a permutation with all distinct run-lengths (the conjectured converse in
A239455); this equivalence is part of the argument for the identity, not a separate target here.

Conventions.
* A permutation of the parts of a partition y is a list l with the same multiset of entries; its
  run-lengths are the lengths of its maximal runs of equal consecutive entries, i.e. of the blocks
  of `l.splitBy (· == ·)`. `validWords y` is the set of permutations of y with all distinct
  run-lengths; A383111(n) counts the partitions y of n with more than one such permutation.
* A239455 (Look-and-Say partitions) is defined verbatim as in the merged statement
  oeis-a239455: for a partition p whose distinct parts y(1) > ... > y(h) occur with multiplicities
  m(1), ..., m(h), LS(p) consists of y(i) copies of m(i) for each i; a partition y of n is
  Look-and-Say if y = LS(p) for some partition p of n. A239455(n) is the number of them.
* A000005(n) is the number of divisors of n, `n.divisors.card`.
* The identity is stated in ℤ for every n ≥ 1.

Numerical check: a Python copy of these definitions gives for A383111, n = 0..20,
  0, 0, 0, 0, 1, 3, 3, 8, 9, 13, 17, 26, 27, 43, 51, 61, 78, 103, 115, 153, 174,
compared with DATA: identical for the first 21 terms. The Look-and-Say count gives
1, 2, 2, 4, 5, 7, 10, 13, 16, 21, 28, 33, 45, 55, 65, 83, 105, 121, 155, 180 for n = 1..20,
identical with the DATA of A239455 (at n = 0 the definition gives 1, DATA has 0; n = 0 is not
part of the claim). The identity holds for n = 1..20 on these values.
-/

namespace OMA.S_oeis_a383111

/-- LS(p): for each distinct part v of p, take v copies of its multiplicity. -/
def LS (p : Multiset ℕ) : Multiset ℕ :=
  ∑ v ∈ p.toFinset, Multiset.replicate v (p.count v)

/-- y is a Look-and-Say partition of n. -/
def IsLookAndSay {n : ℕ} (y : Nat.Partition n) : Prop :=
  ∃ p : Nat.Partition n, LS p.parts = y.parts

/-- The run-lengths of a list: lengths of its maximal runs of equal consecutive entries. -/
def runLengths (l : List ℕ) : List ℕ := (l.splitBy (· == ·)).map List.length

/-- The permutations of the parts of y with all distinct run-lengths. -/
def validWords {n : ℕ} (y : Nat.Partition n) : Set (List ℕ) :=
  {l | (l : Multiset ℕ) = y.parts ∧ (runLengths l).Nodup}

/-- A383111: partitions of n having more than one permutation with all distinct run-lengths. -/
noncomputable def a383111 (n : ℕ) : ℕ :=
  Set.ncard {y : Nat.Partition n | 1 < (validWords y).ncard}

/-- A239455: the number of Look-and-Say partitions of n. -/
noncomputable def a239455 (n : ℕ) : ℕ :=
  Set.ncard {y : Nat.Partition n | IsLookAndSay y}

/-- A000005: the number of divisors of n. -/
def a000005 (n : ℕ) : ℕ := n.divisors.card

theorem main : ∀ n : ℕ, 1 ≤ n → (a383111 n : ℤ) = a239455 n - a000005 n := by
  sorry

end OMA.S_oeis_a383111
