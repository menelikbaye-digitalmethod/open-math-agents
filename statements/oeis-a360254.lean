import Mathlib

/-!
Partitions with more equal neighboring pairs than distinct sizes.

Source: https://oeis.org/A360254 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a360254

open Filter Topology
open scoped Classical

noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    2 * p.parts.dedup.card < p.parts.card)).card

theorem main : Tendsto (fun n : ℕ => (count n : ℝ) / Fintype.card (Nat.Partition n))
    atTop (𝓝 1) := by sorry

end OMA.S_oeis_a360254
