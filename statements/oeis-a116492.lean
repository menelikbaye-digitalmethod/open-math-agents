import Mathlib

/-!
The asymptotic number of partitions into distinct positive integers with odd binary digit sum. The exact limiting constant has the decimal expansion specified in the source.

Source: https://oeis.org/A116492 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a116492

open Filter Topology
open scoped Classical

noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup ∧
    ∀ k ∈ p.parts, Odd ((Nat.digits 2 k).sum))).card

theorem main : Tendsto (fun n : ℕ => (count n : ℝ) * Real.rpow (n : ℝ) (3/4) /
    Real.exp (Real.pi * Real.sqrt ((n : ℝ)/6))) atTop
    (𝓝 (1 / (2 * Real.rpow 12 (1/4)))) := by sorry

end OMA.S_oeis_a116492
