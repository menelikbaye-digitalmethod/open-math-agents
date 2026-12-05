import Mathlib

/-!
# The two diagonals have all the shadows of a unit square

Source: https://mathoverflow.net/questions/425498
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For every linear projection and every point of the square, some
point on one of the diagonals has the same projection. The two
diagonals also have smaller total length than the perimeter.
-/

namespace OMA.S_mo_425498

theorem main :
    (∀ a b x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u+v = 1) ∧ a*u+b*v = a*x+b*y) ∧
    2*Real.sqrt 2 < 4 := by
  sorry

end OMA.S_mo_425498