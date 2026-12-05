import Mathlib

/-! # Volume measures on the common unit tangent bundle
Source: https://mathoverflow.net/questions/370884

Use the common smooth three-manifold of oriented tangent rays (one unit vector per ray for each metric). We prove the result for any compact smooth three-manifold, since genus and curvature do not enter. A positive smooth volume density is expressed in chart coordinates by its positive smooth coefficient times Euclidean volume.
-/
namespace OMA.S_mo_370884
open MeasureTheory Set Manifold
open scoped ContDiff ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinate description of the measure induced by a smooth positive density. -/
def SmoothVolume {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ x : M, let c := chartAt E x
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f c.target ∧ (∀ y ∈ c.target, 0 < f y) ∧
      ∀ s : Set M, MeasurableSet s → s ⊆ c.source →
        μ s = ((volume.restrict c.target).withDensity (fun y => ENNReal.ofReal (f y))) (c '' s)

/-- For the two metric volume forms on the identified unit bundles, and more generally for any two smooth positive volume densities, absolute continuity holds in both directions. -/
theorem main : ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [ConnectedSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] (μ ν : Measure M), SmoothVolume μ → SmoothVolume ν → μ ≪ ν ∧ ν ≪ μ := by sorry
end OMA.S_mo_370884
