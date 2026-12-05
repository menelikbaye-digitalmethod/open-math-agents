import Mathlib

/-!
The least part is the unique mode versus the part one being a mode.

Source: https://oeis.org/A364193 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a364193

open Filter Topology
open scoped Classical

noncomputable def leastUnique (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    ∃ m ∈ p.parts, (∀ j ∈ p.parts, m ≤ j) ∧
      ∀ j ∈ p.parts, j ≠ m → p.parts.count j < p.parts.count m)).card

noncomputable def oneMode (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    1 ∈ p.parts ∧ ∀ j ∈ p.parts, p.parts.count j ≤ p.parts.count 1)).card

theorem main : Tendsto (fun n : ℕ => (leastUnique n : ℝ) / oneMode n)
    atTop (𝓝 1) := by sorry

end OMA.S_oeis_a364193
