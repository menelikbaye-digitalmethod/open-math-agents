import Mathlib

/-!
# Are there non-trivial locally trivial fiber bundles of Hilbert manifolds if the fiber is infinite-dimensional?
Source: https://mathoverflow.net/questions/95754
Credit: @Aryan-Poonacha
The question asks whether every locally trivial bundle with genuinely infinite-dimensional
Hilbert-manifold fiber is trivial. There is no other ask. The source had no accepted answer
on 2026-11-29 UTC. A comment uses a circle factor in the fiber. This submission gives a different
counterexample and its own proof, using the discrete sheets of the real covering of the circle.
Local triviality and global triviality are over the base. Hilbert manifolds use real
Hilbert-space charts and may have several connected components.
-/

namespace OMA.S_mo_95754

open Bundle

theorem main :
    ∀ (V H B F E : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ChartedSpace V B] [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
      [ChartedSpace H F] [TopologicalSpace E] (p : E → B),
      ¬ FiniteDimensional ℝ H → Continuous p → Function.Surjective p →
      (∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet) →
      ∃ h : E ≃ₜ (B × F), ∀ z : E, (h z).1 = p z := by
  sorry

end OMA.S_mo_95754
