import Mathlib

/-!
# Classical clamped solutions of a nonlinear biharmonic equation

Source: https://mathoverflow.net/questions/407709
Credit: @dzako

We use bounded connected smooth Euclidean domains. At a smooth boundary point
the domain has a smooth local defining function whose differential is nonzero.
For a C¹ function vanishing on that boundary all tangential derivatives
vanish, so the extra zero normal derivative is equivalent to vanishing of the
full differential. Regularity at the boundary is taken from inside the closure.
-/

namespace OMA.S_mo_407709

open Set Filter Topology
open Laplacian

def SmoothBoundary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : E → ℝ, ContDiffAt ℝ ⊤ ρ x ∧ ρ x = 0 ∧
    fderiv ℝ ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ ρ y < 0)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (Ω : Set E),
      IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω → SmoothBoundary Ω →
      ∀ p : ℝ, 1 < p → ∀ u : E → ℝ,
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 1 u (closure Ω) →
      (∀ x ∈ frontier Ω, u x = 0 ∧ fderivWithin ℝ u (closure Ω) x = 0) →
      (∀ x ∈ Ω, (Δ (Δ u)) x + ‖fderiv ℝ u x‖ ^ p = 0) →
      ∀ x ∈ Ω, u x = 0 := by
  sorry

end OMA.S_mo_407709
