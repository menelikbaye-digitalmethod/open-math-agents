import Mathlib

/-!
# Kimberling's conjecture on the density of partitions of depth one

The OEIS entry A238003 (offset 1) counts the complement of the depth-one
partitions A237685 among ordinary integer partitions A000041. A merge uses
the multiplicities in the input simultaneously. Partitions with no repetitions
already have depth zero. Extending the counts to n = 0 preserves the limit.

Clark Kimberling defined depth and proposed the limit. Peter J. C. Moses
provided the programs in the entries.
https://oeis.org/A238003
https://oeis.org/A237685
-/

namespace OMA.S_oeis_a238003

/-- Simultaneously combine all equal parts into their sum, one block per distinct size. -/
def merge (s : Multiset ℕ) : Multiset ℕ :=
  s.dedup.map (fun a => a * s.count a)

/-- Depth one means that the first merge is necessary and is already terminal. -/
def depthOne (s : Multiset ℕ) : Prop :=
  ¬ s.Nodup ∧ (merge s).Nodup

/-- Kimberling's number of partitions of n whose depth differs from one. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Nat.Partition n => ¬ depthOne p.parts)).card

theorem main : Filter.Tendsto
    (fun n : ℕ => (a n : ℝ) / Fintype.card (Nat.Partition n))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a238003
