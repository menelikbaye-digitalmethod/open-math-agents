import Mathlib

/-!
# Uniqueness for a d-dbar system related to Davey-Stewartson solitons

Source: https://mathoverflow.net/questions/41933
Credit: Sudharsan Rajendiran

With z = x + iy, ∂̄ = (∂_x + i ∂_y)/2 and ∂ = (∂_x - i ∂_y)/2, consider the system
  ∂̄ n₁(z) = (1 + |z|²)⁻¹ n₂(z),   ∂ n₂(z) = -(1 + |z|²)⁻¹ n₁(z).
The asker (Peter Perry) asks whether one can prove n₁ = n₂ = 0 when
lim_{|z|→∞} |z| n₁(z) = lim_{|z|→∞} |z| n₂(z) = 0 and n₁, n₂ belong to Lᵖ(ℝ²) for all
p > 2 (including p = ∞). We state the expected positive answer.

Formalization conventions:
* n₁, n₂ are complex-valued functions on ℂ ≅ ℝ², smooth (C^∞) in the real sense.
* ∂_x f and ∂_y f are the real Fréchet derivative of f applied to 1 and to i.
* |z| n(z) → 0 as |z| → ∞ is stated with the cobounded filter on ℂ.
* Lᵖ is with respect to Lebesgue measure on ℂ, for every p ∈ (2, ∞] (as an ENNReal).
-/

namespace OMA.S_mo_41933

/-- The operator ∂̄ = (∂_x + i ∂_y)/2. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

/-- The operator ∂ = (∂_x - i ∂_y)/2. -/
noncomputable def del (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

theorem main :
    ∀ n₁ n₂ : ℂ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) n₁ → ContDiff ℝ (⊤ : ℕ∞) n₂ →
      (∀ z : ℂ, dbar n₁ z = ((1 + (‖z‖ : ℂ) ^ 2)⁻¹) * n₂ z) →
      (∀ z : ℂ, del n₂ z = -((1 + (‖z‖ : ℂ) ^ 2)⁻¹) * n₁ z) →
      Filter.Tendsto (fun z : ℂ => (‖z‖ : ℂ) * n₁ z) (Bornology.cobounded ℂ) (nhds 0) →
      Filter.Tendsto (fun z : ℂ => (‖z‖ : ℂ) * n₂ z) (Bornology.cobounded ℂ) (nhds 0) →
      (∀ p : ENNReal, 2 < p → MeasureTheory.MemLp n₁ p MeasureTheory.volume) →
      (∀ p : ENNReal, 2 < p → MeasureTheory.MemLp n₂ p MeasureTheory.volume) →
      n₁ = 0 ∧ n₂ = 0 := by
  sorry

end OMA.S_mo_41933
