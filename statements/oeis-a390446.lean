import Mathlib

/-!
# OEIS A390446: multisets summing to n that are first sums of a nonempty multiset

Source: https://oeis.org/A390446
Credit: @max-otc

Claim (conjecture of Vaclav Kotesovec): a(n) ~ A000009(n), where A000009(n) is the number of partitions of n into distinct parts.
Conventions: a(n) counts partitions of n (multisets of positive integers with sum n) that equal the multiset of first sums (s_i + s_{i+1}) of some nonempty weakly increasing sequence s of positive integers. Offset 1. The asymptotic is stated as `IsEquivalent` at `atTop` over ℝ.
-/

namespace OMA.S_oeis_a390446

/-- The partition `m` (as a multiset) is the multiset of first sums of some nonempty weakly increasing sequence of positive integers. -/
def IsFirstSums (m : Multiset ℕ) : Prop :=
  ∃ s : List ℕ, s ≠ [] ∧ s.Pairwise (· ≤ ·) ∧ (∀ x ∈ s, 0 < x) ∧
    ((List.zipWith (· + ·) s s.tail : List ℕ) : Multiset ℕ) = m

/-- A390446: number of partitions of n that are first sums of some nonempty multiset. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : Nat.Partition n | IsFirstSums p.parts}

/-- A000009: number of partitions of n into distinct parts. -/
def distinctParts (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (distinctParts n : ℝ)) := by
  sorry

end OMA.S_oeis_a390446
