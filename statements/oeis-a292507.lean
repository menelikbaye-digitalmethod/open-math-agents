import Mathlib

/-!
Partitions of n using a subset of n available colors of one, each at most once.

Source: https://oeis.org/A292507 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a292507

open Filter Topology
open scoped Classical

noncomputable def withoutOnes (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition k => 1 ∉ p.parts)).card

noncomputable def colored (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), n.choose k * withoutOnes k

theorem main : Tendsto (fun n : ℕ => Real.log (colored n) /
    (Real.log 2 * (n : ℝ) + Real.pi * Real.sqrt ((n : ℝ) / 3) -
      3 * Real.log n / 2)) atTop (𝓝 1) := by sorry

end OMA.S_oeis_a292507
