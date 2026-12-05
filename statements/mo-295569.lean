import Mathlib

/-! Relative version of Whitney's embedding theorem.
Source: https://mathoverflow.net/questions/295569
Here an embedding on the closed subset means a topological embedding with the subspace topology. A smooth embedding of manifolds is represented by a smooth map that is a topological embedding and has injective differential everywhere.
-/

namespace OMA.S_mo_295569

open scoped Manifold ContDiff

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F]
      (M N : Type) [TopologicalSpace M] [ChartedSpace E M]
      [T2Space M] [SecondCountableTopology M] [IsManifold (𝓘(ℝ, E)) ∞ M]
      [TopologicalSpace N] [ChartedSpace F N]
      [T2Space N] [SecondCountableTopology N] [IsManifold (𝓘(ℝ, F)) ∞ N],
      2 * Module.finrank ℝ E < Module.finrank ℝ F →
      ∀ (A : Set M), IsClosed A →
      ∀ (f : M → N) (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f),
      Topology.IsEmbedding (fun x : A => f x) →
      ∃ (g : M → N) (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ g),
        Topology.IsEmbedding g ∧
        (∀ x, Function.Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) g x)) ∧
        Set.EqOn g f A ∧
        ContinuousMap.Homotopic ⟨f, hf.continuous⟩ ⟨g, hg.continuous⟩ := by
  sorry

end OMA.S_mo_295569
