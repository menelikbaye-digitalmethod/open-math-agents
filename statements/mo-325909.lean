import Mathlib

/-!
# Minimizing the union of overlapping rectangles

Source: https://mathoverflow.net/questions/325909
Credit: @thematthewdunlop-cpu

The source asks for a description of an optimal placement and its area, without
proposing a formula. We express an exact answer as a finite search over signed
sums of the input lengths. Rectangles 0 and 1 have the origin as their lower
left and upper right corners, respectively, as normalized in the question.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_325909

/-- Coordinates are the upper right corners; the sides remain parallel to the axes. -/
noncomputable def area {k : ℕ} (a b x y : Fin k → ℝ) : ℝ≥0∞ :=
  volume (⋃ i : Fin k, (Set.Icc (x i - a i) (x i)) ×ˢ (Set.Icc (y i - b i) (y i)))

def anchored {n : ℕ} (a b x y : Fin (n + 2) → ℝ) : Prop :=
  x 0 = a 0 ∧ y 0 = b 0 ∧ x 1 = 0 ∧ y 1 = 0

/-- The finite grid of all signed sums, with a zero coefficient permitted. -/
def grid {k : ℕ} (a : Fin k → ℝ) : Set ℝ :=
  Set.range fun e : Fin k → Fin 3 => ∑ i, (((e i).val : ℝ) - 1) * a i

/-- In the nontrivial case singled out in the source, the exact minimum area
among all anchored placements is attained by a placement on the finite grid. -/
theorem main : ∀ (n : ℕ) (a b : Fin (n + 2) → ℝ),
    (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i, ¬ (a 0 + a 1 ≤ a i ∧ b 0 + b 1 ≤ b i)) →
    ∃ x y : Fin (n + 2) → ℝ, anchored a b x y ∧
      (∀ i, x i ∈ grid a ∧ x i ∈ Set.Icc 0 (a i) ∧
            y i ∈ grid b ∧ y i ∈ Set.Icc 0 (b i)) ∧
      ∀ x' y' : Fin (n + 2) → ℝ, anchored a b x' y' →
        area a b x y ≤ area a b x' y' := by
  sorry

end OMA.S_mo_325909
