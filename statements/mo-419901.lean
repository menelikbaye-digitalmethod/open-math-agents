import Mathlib

/-! Source: https://mathoverflow.net/questions/419901 -/

namespace OMA.S_mo_419901

open scoped Manifold Topology

-- P is the phase manifold, X the Hamiltonian vector field, and rho the pullback
-- of the boundary defining function along the bundle projection.
noncomputable def lie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    (X : (p : P) → TangentSpace (𝓘(ℝ, E)) p) (rho : P → ℝ) (p : P) : ℝ :=
  mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) rho p (X p)

/-- A lifted defining function with vanishing first Hamiltonian derivative and negative second Hamiltonian derivative is strictly negative along the projected trajectory immediately on both sides of tangency. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Type) [TopologicalSpace P] [ChartedSpace E P] [IsManifold (𝓘(ℝ, E)) 1 P]
    (X : (p : P) → TangentSpace (𝓘(ℝ, E)) p) (rho : P → ℝ) (γ : ℝ → P),
    (∀ᶠ t in 𝓝 0, MDiffAt γ t ∧
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1 = X (γ t) ∧ MDiffAt rho (γ t)) →
    MDiffAt (lie X rho) (γ 0) →
    rho (γ 0) = 0 → lie X rho (γ 0) = 0 → lie X (lie X rho) (γ 0) < 0 →
    ∀ᶠ t in 𝓝[≠] 0, rho (γ t) < 0 := by sorry

end OMA.S_mo_419901
