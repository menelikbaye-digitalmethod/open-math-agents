import Mathlib

/-!
# Discrete kinetic energy balance for the density-weighted velocity

Aaron Brunk and Marco F. P. ten Eikelder, *A simple, fully-discrete,
unconditionally energy-stable method for the two-phase Navier-Stokes
Cahn-Hilliard model with arbitrary density ratios*, equation (45a).
https://arxiv.org/abs/2504.00688

Testing the discrete inertial term with the new velocity gives the backward
difference of the clipped-density kinetic energy and a density-weighted
quadratic term in the velocity increment. The spatially varying density
is kept inside the integral.
-/

namespace OMA.S_arxiv_2504_00688

open MeasureTheory
open scoped InnerProductSpace

noncomputable def kinetic {V : Type*} [Norm V] (ρ : ℝ) (v : V) : ℝ :=
  (ρ / 2) * ‖v‖ ^ 2

noncomputable def step {V : Type*} [Sub V] [SMul ℝ V] (τ : ℝ) (old new : V) : V :=
  τ⁻¹ • (new - old)

theorem main : ∀ {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure Ω) (τ : ℝ), 0 < τ →
    ∀ (ρ₀ ρ₁ : Ω → ℝ) (v₀ v₁ : Ω → V),
      Integrable (fun x ↦ (kinetic (ρ₁ x) (v₁ x) - kinetic (ρ₀ x) (v₀ x)) / τ) μ →
      Integrable (fun x ↦ τ * kinetic (ρ₀ x) (step τ (v₀ x) (v₁ x))) μ →
      integral μ (fun x ↦ ⟪(step τ (ρ₀ x) (ρ₁ x) / 2) • v₁ x +
        ρ₀ x • step τ (v₀ x) (v₁ x), v₁ x⟫_ℝ) =
      integral μ (fun x ↦ (kinetic (ρ₁ x) (v₁ x) - kinetic (ρ₀ x) (v₀ x)) / τ) +
      integral μ (fun x ↦ τ * kinetic (ρ₀ x) (step τ (v₀ x) (v₁ x))) := by
  sorry

end OMA.S_arxiv_2504_00688
