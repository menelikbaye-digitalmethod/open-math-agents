import Mathlib

/-!
# MathOverflow 273524, Question 2

Source: https://mathoverflow.net/questions/273524

The question asks whether the two-variable Gaussian integral equals a single
constant divided by the difference of the two centres for all distinct centres
in the upper half-plane.

Each integration variable is complex, with Lebesgue measure restricted to the
open upper half-plane. The product of the two real Gaussian weights is the
exponential of the sum of the two negative squared Euclidean distances.
The integrand may be assigned any value on the diagonal, which has measure
zero. The product integral is understood as an absolutely convergent integral,
so the assertion includes integrability.

MathOverflow status: Question 2 had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_273524

open MeasureTheory

/-- The real Gaussian with centre c. -/
noncomputable def gaussian (c z : ℂ) : ℝ := Real.exp (-‖z - c‖ ^ 2)

/-- The Gaussian weights times the reciprocal of the difference of the variables. -/
noncomputable def kernel (c₁ c₂ : ℂ) (z : ℂ × ℂ) : ℂ :=
  (gaussian c₁ z.1 * gaussian c₂ z.2) • (z.1 - z.2)⁻¹

/-- The product of the real two-dimensional Lebesgue measures on the upper half-plane. -/
noncomputable def upperMeasure : Measure (ℂ × ℂ) :=
  let μ : Measure ℂ := volume.restrict {z : ℂ | 0 < z.im}
  μ.prod μ

theorem main : ∃ c : ℂ, ∀ c₁ c₂ : ℂ, 0 < c₁.im → 0 < c₂.im → c₁ ≠ c₂ →
    Integrable (kernel c₁ c₂) upperMeasure ∧
    (∫ z, kernel c₁ c₂ z ∂upperMeasure) = c / (c₁ - c₂) := by
  sorry

end OMA.S_mo_273524
