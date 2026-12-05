import Mathlib

/-!
The conjectured lower asymptotic envelope for partitions with largest part at most the square root of their argument. The saddle equation specifies the growth base and the lower-envelope constant.

Source: https://oeis.org/A097356 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a097356

open Filter Topology
open scoped Classical

noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => ∀ k ∈ p.parts, k*k ≤ n)).card

theorem main : ∃ v : ℝ, 0 < v ∧ v^2 = (∫ t in (0:ℝ)..v, t/(Real.exp t-1)) ∧
    let b := 1 - Real.exp (-v)
    let d := Real.exp (2*v)/b
    Filter.liminf (fun n : ℕ => (n : ℝ) * count n / Real.rpow d (Real.sqrt n)) atTop =
      v*b/(2*Real.pi*Real.sqrt (2-3*Real.exp (-v))) := by sorry

end OMA.S_oeis_a097356
