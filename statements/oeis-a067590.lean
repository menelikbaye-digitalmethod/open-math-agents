import Mathlib

/-!
The asymptotic number of partitions into positive integers with odd binary digit sum. The constant lies in the decimal interval specified in the source.

Source: https://oeis.org/A067590 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a067590

open Filter Topology
open scoped Classical

noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    ∀ k ∈ p.parts, Odd ((Nat.digits 2 k).sum))).card

theorem main : ∃ c : ℝ, 221864833 / 1000000000 ≤ c ∧ c < 221864834 / 1000000000 ∧
    Tendsto (fun n : ℕ => (count n : ℝ) * Real.rpow (n : ℝ) (5/8) /
      Real.exp (Real.pi * Real.sqrt ((n : ℝ)/3))) atTop (𝓝 c) := by sorry

end OMA.S_oeis_a067590
