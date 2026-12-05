import Mathlib

open Manifold
open scoped ContDiff

namespace OMA.S_mo_434432

abbrev SurfaceModel := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

def parameterInterval : Set ℝ := Set.Icc 0 1

/-- A smooth curve is represented by an embedded regular arc.
Congruence is imposed on the images of the arcs. -/
def IsSmoothArc (c : ℝ → Ambient) : Prop :=
  ContDiffOn ℝ ∞ c parameterInterval ∧
  Set.InjOn c parameterInterval ∧
  ∀ t ∈ parameterInterval, derivWithin c parameterInterval t ≠ 0

/-- MathOverflow 434432. Does every smooth connected closed surface in
Euclidean three-space contain three distinct smooth curves that are
pairwise congruent by isometries of the ambient space? -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace SurfaceModel M]
      [IsManifold 𝓘(ℝ, SurfaceModel) ∞ M]
      (e : M → Ambient), Topology.IsEmbedding e →
      IsImmersion 𝓘(ℝ, SurfaceModel) 𝓘(ℝ, Ambient) ∞ e →
      ∃ c : Fin 3 → ℝ → Ambient,
        (∀ i, IsSmoothArc (c i) ∧ c i '' parameterInterval ⊆ Set.range e) ∧
        Function.Injective (fun i => c i '' parameterInterval) ∧
        ∀ i j, ∃ T : Ambient ≃ᵢ Ambient, T '' (c i '' parameterInterval) = c j '' parameterInterval := by
  sorry

end OMA.S_mo_434432
