import Mathlib

/-! Source: https://mathoverflow.net/questions/425608 -/

namespace OMA.S_mo_425608

open MeasureTheory
open scoped RealInnerProductSpace

/-- The remaining first-variation integral in Huisken’s estimate is bounded by the two gradient-energy integrals. -/
theorem main : ∀ {M E : Type} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure M) (H f : M → ℝ) (gradH gradf : M → E) (p σ η : ℝ),
    2 ≤ p → 0 ≤ σ → σ ≤ 1 / 2 → 0 < η →
    (∀ x, 0 < H x) → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ H x ^ σ) →
    let A := fun x => f x ^ (p - 1) / H x ^ (2 - σ) * ‖gradH x‖ ^ 2;
    let B := fun x => f x ^ (p - 2) * ‖gradf x‖ ^ 2;
    let R := fun x => 4 / H x * f x ^ (p - 1) * (inner ℝ (gradf x) (gradH x));
    Integrable A μ → Integrable B μ → Integrable R μ →
    (∫ x, R x ∂μ) ≤ 4 * η * (∫ x, A x ∂μ) + η⁻¹ * (∫ x, B x ∂μ) := by sorry

end OMA.S_mo_425608
