import Mathlib

/-!
# An isoperimetric inequality for "order" polytopes

Source: https://mathoverflow.net/questions/79646
Credit: @marcusbuffett

Use the axis-aligned grid of closed boxes of side length 1/k in the unit
cube. The order constraints come from a partial order on the coordinates.
The boundary meets at most (2d + 3d²)k^(d-1) boxes in dimension d, and at
least (k / d)^d boxes are contained, with integer division in that bound.
In particular the ratio is O(1/k) for fixed d as the grid is refined.
-/

open Set

namespace OMA.S_mo_79646

def polytope (ι : Type*) [PartialOrder ι] : Set (ι → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 1) ∧ ∀ i j, i ≤ j → x i ≤ x j}

def cell {ι : Type*} {k : ℕ} (a : ι → Fin k) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Icc ((a i : ℕ) / (k : ℝ)) (((a i : ℕ) + 1) / (k : ℝ))}

theorem main : ∀ (ι : Type) [Fintype ι] [PartialOrder ι] (d k : ℕ),
    Fintype.card ι = d + 1 → 0 < k →
    ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard
        ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d ∧
      (k / (d + 1)) ^ (d + 1) ≤
        ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard := by
  sorry

end OMA.S_mo_79646
