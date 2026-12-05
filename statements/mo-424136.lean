import Mathlib

/-!
# Pairs vs. two pieces: is the usual proof model-theoretically-optimal?

Source: https://mathoverflow.net/questions/424136
Credit: @zarnab222-dev

The source starts from the fact: There is an equality between the numbers (up to isomorphism
in the appropriate sense) of partitions of a finite set into at most two pieces and of
partitions of that set into pieces with at most two elements. Up to isomorphism, a partition
of an n-element set is the integer partition of n given by its block sizes, so this says that
the number of partitions of n into at most two parts equals the number of partitions of n
into parts of size at most 2. This states that equality for every n, with Mathlib's
`Nat.Partition n` (multisets of positive integers summing to n).
-/

namespace OMA.S_mo_424136

theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun p : n.Partition => Multiset.card p.parts ≤ 2)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2)).card := by
  sorry

end OMA.S_mo_424136
