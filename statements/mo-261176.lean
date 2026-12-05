import Mathlib

/-!
The question asks for a monotone convergence theorem for stochastic integrals. This file states
the classical monotone convergence theorem it extends, for functions on ℝ with Lebesgue measure:
for a monotone sequence of measurable fₙ : ℝ → [0, ∞], ∫ sup fₙ = sup ∫ fₙ.

Source: https://mathoverflow.net/questions/261176
-/

namespace OMA.S_mo_261176

open MeasureTheory

/-- The monotone convergence theorem. -/
theorem main : ∀ f : ℕ → ℝ → ENNReal, (∀ n, Measurable (f n)) → Monotone f →
    ∫⁻ x, ⨆ n, f n x = ⨆ n, ∫⁻ x, f n x := by
  sorry

end OMA.S_mo_261176
