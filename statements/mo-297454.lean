import Mathlib

/-!
# Is there any precedent in mathematics where closed-form relations between trigonometric and inverse trigonometric functions arise?

Source: https://mathoverflow.net/questions/297454
Credit: @marcusbuffett
-/

namespace OMA.S_mo_297454

open scoped BigOperators

/-- Two closed-form relations involving the real arctangent. The first
evaluates a composition with the sine and the second uses the principal
complex logarithm. Both hold on the entire real line. -/
theorem main : ∀ x : ℝ,
    Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) ∧
    ((Real.arctan x : ℝ) : ℂ) =
      -(Complex.I) / 2 * Complex.log ((1 + (x : ℂ) * Complex.I) /
        (1 - (x : ℂ) * Complex.I)) := by sorry

end OMA.S_mo_297454
