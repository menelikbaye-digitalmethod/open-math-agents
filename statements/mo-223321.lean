import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_223321

abbrev Plane := ℝ × ℝ
abbrev Entry (n : ℕ) := ZMod (2 ^ n)

/-- The defining laws of the classical Laver table, with the last entry represented by zero. -/
def IsLaverTable {n : ℕ} (op : Entry n → Entry n → Entry n) : Prop :=
  (∀ x, op x 1 = x + 1) ∧
  (∀ x y z, op x (op y z) = op (op x y) (op x z))

/-- Convert the residue back to the source's numbering from 1 to 2^n. -/
noncomputable def coordinate {n : ℕ} (x : Entry n) : ℝ :=
  (if x = 0 then (2 : ℝ) ^ n else (x.val : ℝ)) / (2 : ℝ) ^ n

def tablePoints {n : ℕ} (op : Entry n → Entry n → Entry n) : Set Plane :=
  Set.range fun pair : Entry n × Entry n => (coordinate pair.1, coordinate (op pair.1 pair.2))

/-- Retain the three corner triangles at each step, starting above the diagonal of the unit square. -/
def gasketStage : ℕ → Set Plane
  | 0 => {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}
  | k + 1 =>
      (fun p : Plane => (2 : ℝ)⁻¹ • p) '' gasketStage k ∪
      (fun p : Plane => (2 : ℝ)⁻¹ • (p + (0, 1))) '' gasketStage k ∪
      (fun p : Plane => (2 : ℝ)⁻¹ • (p + (1, 1))) '' gasketStage k

def gasketWithTopEdge : Set Plane :=
  (⋂ k, gasketStage k) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ))

/-- MathOverflow 223321. Do the plotted Laver tables converge in Hausdorff
distance to the upper-left Sierpinski triangle together with the top edge? -/
theorem main :
    ∀ op : (n : ℕ) → Entry n → Entry n → Entry n,
      (∀ n, IsLaverTable (op n)) →
      Tendsto (fun n => Metric.hausdorffDist (tablePoints (op n)) gasketWithTopEdge)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_223321
