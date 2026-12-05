import Mathlib

/-!
# A374505: Maximum number of unit squares aligned with unit-spaced horizontal lines that can be enclosed by a circle of diameter n.

Source: https://oeis.org/A374505
Credit: @Aryan-Poonacha

Lengths below are in half-unit lengths, so the circle has radius n and each
square has half-side one. Boundary contact is allowed. A square is contained
exactly when its farthest corner is contained.

For the construction in the entry, translate the circle to the origin.
Relabeling the horizontal grid lines, then reflecting about the horizontal axis
if needed, makes the grid offset t lie in [0,1]. A row of k squares occupies
horizontal span at least 2k. Centering k touching squares about the vertical
axis attains that span and fits precisely when both extreme row edges satisfy
the disk inequality. Rows outside the indices from -n to n lie outside the disk.
-/

namespace OMA.S_oeis_a374505

def Packing (n k : ℕ) (p : Fin k → ℝ × ℝ) : Prop :=
  (∀ i, (|(p i).1| + 1)^2 + (|(p i).2| + 1)^2 ≤ (n : ℝ)^2) ∧
  (∀ i j, i ≠ j → 2 ≤ |(p i).1 - (p j).1| ∨ 2 ≤ |(p i).2 - (p j).2|)

def RowsFit (n : ℕ) (t : ℝ) (c : Fin (2*n+1) → ℕ) : Prop :=
  ∀ i, c i ≠ 0 →
    let y := t + 2 * ((i.val : ℝ) - n)
    (c i : ℝ)^2 + y^2 ≤ (n : ℝ)^2 ∧ (c i : ℝ)^2 + (y+2)^2 ≤ (n : ℝ)^2

theorem main :
    ∀ (n k : ℕ) (p : Fin k → ℝ × ℝ), Packing n k p →
      ∃ (t : ℝ) (c : Fin (2*n+1) → ℕ), t ∈ Set.Icc 0 1 ∧ RowsFit n t c ∧
        k ≤ ∑ i, c i := by
  sorry

end OMA.S_oeis_a374505
