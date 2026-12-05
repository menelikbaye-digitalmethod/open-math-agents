import Mathlib

/-!
# Do cyclic product vectors generatating irreducible representation of a Lie group come from a unique orbit?

Source: https://mathoverflow.net/questions/160194
Credit: @Aryan-Poonacha

Are vectors $\phi$ and $\psi$ related by the action of $G$?
No. I read the question, its unaccepted answer and the comments on
2026-11-29 UTC. The answer discusses a different tensor-product
question. The counterexample and its proof are this submission's own.
The equality of the two rank-one projectors means equality of the two
complex lines. The Hilbert tensor square is specified by its pure
tensors, their inner products and dense span. The examples named in
the motivation and the compact connected case are not separate asks.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_160194

noncomputable def cyclicSpace {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : Representation ℂ G H) (x : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range (fun g : G => ρ g x))).topologicalClosure

def cyclicIrreducible {G H : Type} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : Representation ℂ G H) (x : H) : Prop :=
  x ≠ 0 ∧ ∀ y ∈ cyclicSpace ρ x, y ≠ 0 → cyclicSpace ρ y = cyclicSpace ρ x

theorem main :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
        [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
        (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : Representation ℂ G H) (τ : Representation ℂ G K) (P : H →ₗ[ℂ] H →ₗ[ℂ] K),
      (∀ g x, ‖ρ g x‖ = ‖x‖) → (∀ x : H, Continuous (fun g : G => ρ g x)) →
      (∀ x : H, x ≠ 0 → cyclicSpace ρ x = ⊤) →
      (∀ x y u v, inner ℂ (P x y) (P u v) = inner ℂ x u * inner ℂ y v) →
      (Submodule.span ℂ (Set.range (fun p : H × H => P p.1 p.2))).topologicalClosure = ⊤ →
      (∀ g w, ‖τ g w‖ = ‖w‖) → (∀ g x y, τ g (P x y) = P (ρ g x) (ρ g y)) →
      ∀ φ ψ : H, cyclicIrreducible τ (P φ φ) → cyclicIrreducible τ (P ψ ψ) →
        ∃ (g : G) (c : ℂ), c ≠ 0 ∧ ρ g φ = c • ψ) := by
  sorry

end OMA.S_mo_160194
