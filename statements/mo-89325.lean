import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian type integral with inverse square root

Source: https://mathoverflow.net/questions/89325.
Credit: @yhay81

The question asks for a closed form of
`∫_{-∞}^{∞} (x² + a²)^{-1/2} exp(-x²/2 + i x b) dx` for real `a` and `b`, adding that `a` could be
zero. A comment asks whether the integral diverges when `a = 0`, and the answer agrees.

Stated here: for `a = 0` and every real `b`, the integrand
`x ↦ (x² + 0²)^{-1/2} exp(-x²/2 + i x b)` is not Lebesgue integrable on `ℝ` (its absolute value is
`exp(-x²/2) / |x|`, which is not integrable near `0`). At `x = 0` the integrand takes the value `0`
(`Real.sqrt 0 = 0` and `0⁻¹ = 0` in `Mathlib`), which does not matter for integrability.

Not stated here: the closed form asked for `a ≠ 0` (the answer gives Bessel function formulas for
`b = 0` and for a related integral without the Gaussian factor).
-/

namespace OMA.S_mo_89325

/-- The integrand `x ↦ (x² + a²)^{-1/2} exp(-x²/2 + i x b)`. -/
noncomputable def integrand (a b : ℝ) (x : ℝ) : ℂ :=
  (((Real.sqrt (x ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * x * b)

/-- For `a = 0` the integral diverges: the integrand is not integrable on `ℝ`, for every `b`. -/
theorem main : ∀ b : ℝ, ¬ MeasureTheory.Integrable (integrand 0 b) := by
  sorry

end OMA.S_mo_89325
