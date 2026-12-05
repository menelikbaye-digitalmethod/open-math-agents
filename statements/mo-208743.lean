import Mathlib

/-!
# The one-dimensional case of the multiple integral
The question asks for an integral over ordered nonnegative variables with a
product of hyperbolic sines over pairs. When n = 1 the product is empty,
so the integral is the half-Gaussian integral √π/2. Omitting the single
endpoint 0 does not change this Lebesgue integral.

Source: https://mathoverflow.net/questions/208743
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open MeasureTheory Set
namespace OMA.S_mo_208743

theorem main : (∫ x in Ioi (0:ℝ), Real.exp (-(x^2))) = Real.sqrt Real.pi / 2 := by sorry

end OMA.S_mo_208743