import Mathlib

/-!
# A triangle with prescribed medians
The question recalls that if three positive numbers `x, y, z` are the side lengths of some
triangle, then there is a triangle whose medians have lengths `x, y, z`. This file formalizes
exactly this classical fact (not the statement about angle bisectors, nor the question about
further results of this type). Points of the plane are pairs of reals and the length of a
vector is the explicit Euclidean formula `sqrt (u^2 + v^2)`. The triangle is non-degenerate:
the cross product of two of its edge vectors is nonzero. The median from a vertex joins it to
the midpoint of the opposite side.

Source: https://mathoverflow.net/questions/56914

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_56914

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x < y + z → y < x + z → z < x + y →
    ∃ A B C : ℝ × ℝ,
      (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 ∧
      Real.sqrt ((A.1 - (B.1 + C.1) / 2) ^ 2 + (A.2 - (B.2 + C.2) / 2) ^ 2) = x ∧
      Real.sqrt ((B.1 - (A.1 + C.1) / 2) ^ 2 + (B.2 - (A.2 + C.2) / 2) ^ 2) = y ∧
      Real.sqrt ((C.1 - (A.1 + B.1) / 2) ^ 2 + (C.2 - (A.2 + B.2) / 2) ^ 2) = z := by sorry

end OMA.S_mo_56914
