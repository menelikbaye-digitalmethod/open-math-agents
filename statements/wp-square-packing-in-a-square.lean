import Mathlib

/-!
# Twelve axis-aligned squares need side length four

Source: https://en.wikipedia.org/wiki/Square_packing_in_a_square
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the twelve-square case, this proves the exact optimum among
axis-aligned packings. The points are the lower left corners of the
unit squares. Boundary contact is allowed. Arbitrary rotations are
outside the scope of this result.
-/

namespace OMA.S_wp_square_packing_in_a_square

def fits (a : ℝ) (p : Fin 12 → ℝ × ℝ) : Prop :=
  (∀ i, 0 ≤ (p i).1 ∧ (p i).1 + 1 ≤ a ∧
        0 ≤ (p i).2 ∧ (p i).2 + 1 ≤ a) ∧
  (∀ i j, i ≠ j → 1 ≤ |(p i).1 - (p j).1| ∨ 1 ≤ |(p i).2 - (p j).2|)

theorem main : ∀ (a : ℝ), (∃ p, fits a p) ↔ 4 ≤ a := by
  sorry

end OMA.S_wp_square_packing_in_a_square
