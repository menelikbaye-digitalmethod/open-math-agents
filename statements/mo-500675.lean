import Mathlib

/-!
# Smoothability of compact four-manifolds that topologically immerse into five-space

Source: https://mathoverflow.net/questions/500675

We state the affirmative answer to the question in the body. A topological immersion
is a map that restricts to a topological embedding near every point, as in the source.
Smoothability is the existence of a smooth atlas for the given topology.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_500675

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- A topological immersion is locally a topological embedding. -/
def IsTopologicalImmersion {M : Type*} [TopologicalSpace M] (f : M → E5) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    Topology.IsEmbedding (fun y : U => f y)

/-- There is a compatible smooth atlas on the given topological space. -/
def Smoothable (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ charts : ChartedSpace E4 M,
    letI := charts
    IsManifold (𝓘(ℝ, E4)) ∞ M

theorem main : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E4 M],
    (∃ f : M → E5, IsTopologicalImmersion f) → Smoothable M := by
  sorry

end OMA.S_mo_500675
