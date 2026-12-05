import Mathlib

/-!
# The principal-logarithm formula for the fractional part in an integral

Source: https://mathoverflow.net/questions/140084
Credit: @marcusbuffett

Question 1, with the principal logarithm specified in the question.
-/

namespace OMA.S_mo_140084

noncomputable def F (x : ℝ) : ℂ :=
  Complex.I * Complex.log (-Complex.exp (-2 * Complex.I * Real.pi * x)) /
    (2 * Real.pi) + 1 / 2

theorem main :
    ∀ (a b : ℝ) (f : ℂ → ℂ),
      (∫ x in a..b, f (Int.fract (α := ℝ) x : ℂ)) = (∫ x in a..b, f (F x)) := by sorry

end OMA.S_mo_140084
