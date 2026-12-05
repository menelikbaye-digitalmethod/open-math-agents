import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Irreducible partitions into smaller squares (OEIS A109036)

Franklin T. Adams-Watters conjectured that the number of these partitions tends to infinity.
See https://oeis.org/A109036.
-/

namespace OMA.S_oeis_a109036

/-- Each part is a square below `n`. No submultiset of at least two parts sums to a square
below `n`, even when parts are repeated. -/
def IsIrreducibleSquarePartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ k ∈ p.parts, k < n ∧ IsSquare k) ∧
  ∀ s : Multiset ℕ, s ≤ p.parts → 2 ≤ s.card → s.sum < n → ¬ IsSquare s.sum

noncomputable def partitionCount (n : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition n // IsIrreducibleSquarePartition p}

theorem main : Filter.Tendsto partitionCount Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a109036
