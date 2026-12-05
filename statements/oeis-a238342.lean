import Mathlib

/-!
The general conjecture for every fixed positive multiplicity of the smallest part in an ordered composition.

Source: https://oeis.org/A238342 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a238342

open Filter Topology
open scoped Classical

noncomputable def count (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Composition n => ∃ m ∈ c.blocks,
    (∀ j ∈ c.blocks, m ≤ j) ∧ c.blocks.count m = k).card

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2

theorem main : ∀ k : ℕ, 0 < k → Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (count n k : ℝ))
    (fun n : ℕ => (n:ℝ)^k * phi^n /
      (phi^(2*k+1) * (Real.sqrt 5)^(k+1) * k.factorial)) := by sorry

end OMA.S_oeis_a238342
