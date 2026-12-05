import Mathlib

/-!
# The Hubbard-Stratonovich transformation

The question recalls the Hubbard-Stratonovich transformation
`exp(x^2) = (1 / sqrt(4 π)) ∫_{-∞}^{+∞} exp(-u^2/4 - x u) du`,
which writes the exponential of a square as a Gaussian integral.

This file formalizes exactly this displayed identity for every real `x` (the Lebesgue
integral over `ℝ`; the integrand is integrable, so no value is forced by a junk
convention). The generalization to a product `x y` asked in the question is not part of
this statement.

Source: https://mathoverflow.net/questions/133450
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_133450

theorem main : ∀ x : ℝ,
    Real.exp (x ^ 2) =
      (1 / Real.sqrt (4 * Real.pi)) * ∫ u : ℝ, Real.exp (-(u ^ 2) / 4 - x * u) := by sorry

end OMA.S_mo_133450
