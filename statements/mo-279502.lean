import Mathlib

/-!
# Affine solutions of a functional equation

The question asks for nonconstant solutions of its functional equation.
For positive a, this proves that no affine real function F(x) = cx + d
with F(1) ≠ 0 can be a nonconstant solution.

Source: https://mathoverflow.net/questions/279502
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_279502

theorem main : ∀ a c d : ℝ, 0 < a → c + d ≠ 0 →
    (∀ x : ℝ, (c * x + d) / (c + d) =
      2 * (c * ((1 + x) ^ 2 / (4 * a)) + d) - (c * (x / a) + d)) →
    c = 0 := by sorry

end OMA.S_mo_279502