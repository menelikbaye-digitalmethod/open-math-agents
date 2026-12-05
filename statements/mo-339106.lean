import Mathlib

/-!
MathOverflow 339106. Bounding a mean using sampled exponential moments.
https://mathoverflow.net/questions/339106
Credit: @marcusbuffett

For every positive sample index k and every real centering parameter b
we give a computable upper bound using only the three observations at
k, 2k and 3k. One may take the infimum of these bounds.
-/
namespace OMA.S_mo_339106
open MeasureTheory

noncomputable def sample {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (α : ℝ) (k : ℕ) : ℝ := ∫ ω, Real.exp (k * α * X ω) ∂μ

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (α : ℝ), 0 < α → α < 1 → Integrable X μ →
    (∀ k : ℕ, Integrable (fun ω ↦ Real.exp (k * α * X ω)) μ) →
    ∀ (k : ℕ), 0 < k → ∀ b : ℝ,
    (∫ ω, X ω ∂μ) ≤ (b - 11/6 + 3 * Real.exp (-b) * sample μ X α k -
      (3/2) * (Real.exp (-b))^2 * sample μ X α (2*k) +
      (1/3) * (Real.exp (-b))^3 * sample μ X α (3*k)) / (k * α) := by sorry
end OMA.S_mo_339106
