import Mathlib

/-!
# The fixed-point equation for √2's continued fraction

The tail √2−1 is a positive fixed point of t ↦ 1/(2+t), giving the algebraic
period-one relation behind √2 = [1;2,2,…]. This is a quadratic constructible
example; it does not classify continued fractions of constructible numbers.

Source: https://mathoverflow.net/questions/454621
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_454621

theorem main : let t : ℝ := Real.sqrt 2 - 1
  0 < t ∧ t < 1 ∧ t = 1/(2+t) ∧ 1+t = Real.sqrt 2 := by sorry

end OMA.S_mo_454621