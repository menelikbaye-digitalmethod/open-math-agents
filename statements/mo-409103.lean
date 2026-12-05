import Mathlib
/-! # Asymptotics for repulsive aggregation(-diffusion) equation
https://mathoverflow.net/questions/409103

In dimension two take the repulsive potential `W(z) = -‖z‖²/2`, whose gradient is `-z`, and zero diffusion. We use the force-convolution form of the classical equation. -/
namespace OMA.S_mo_409103
open MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable def force (u : E → ℝ) (x : E) : E := ∫ y, u y • (-(x-y))
noncomputable def flux (u : E → ℝ) (x : E) := u x • force u x
noncomputable def divFlux (u : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ (flux u) x (EuclideanSpace.single i 1)) i
theorem main : ∀ (ρ : ℝ → E → ℝ), (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) →
    (∀ t ≥ 0, Integrable (ρ t) ∧ (∫ y, ρ t y) = 1 ∧
      Integrable (fun y => ρ t y • y) ∧ (∫ y, ρ t y • y) = 0) →
    (∀ t ≥ 0, Differentiable ℝ (ρ t)) →
    (∀ t ≥ 0, ∀ x, HasDerivAt (fun s => ρ s x) (divFlux (ρ t) x) t) →
    ∀ t ≥ 0, ρ t 0 = ρ 0 0 * Real.exp (-2*t) := by sorry
end OMA.S_mo_409103
