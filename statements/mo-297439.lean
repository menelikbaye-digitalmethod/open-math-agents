import Mathlib

/-!
# Norm identity for the two-dimensional example

For n = 2, the three components displayed in the question satisfy the
following identity: the sum of their squares is (|z₁|² + |z₂|²)². This
verifies the norm relation underlying that example; it does not calculate
the degree of the induced map.

Source: https://mathoverflow.net/questions/297439
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_297439

theorem main : ∀ z w : ℂ,
    (Complex.normSq z - Complex.normSq w) ^ 2 +
      (2 * (z * star w).re) ^ 2 + (2 * (z * star w).im) ^ 2 =
      (Complex.normSq z + Complex.normSq w) ^ 2 := by sorry

end OMA.S_mo_297439