import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Distance minimizing curve

Source: https://mathoverflow.net/questions/487298

For any finite-dimensional smooth Riemannian manifold and any compact real interval `[a,b]`,
ask whether every continuous rectifiable curve of length equal to the distance between its
endpoints is smooth on `[a,b]`. Mathlib's `eVariationOn` is the metric length, the supremum
of the sums of successive distances along ordered partitions. `BoundedVariationOn` asserts
that this length is finite. `IsRiemannianManifold` identifies the ambient extended distance
with the distance induced by the smooth Riemannian metric. The smoothness conclusion concerns
the given parametrization.
-/

open Set Manifold Bundle
open scoped Bundle ContDiff

namespace OMA.S_mo_487298

/-- Is a rectifiable distance-minimizing curve smooth in its given parameter? -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      (a b : ℝ) (γ : ℝ → M),
      a ≤ b → ContinuousOn γ (Icc a b) → BoundedVariationOn γ (Icc a b) →
      eVariationOn γ (Icc a b) = edist (γ a) (γ b) →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc a b) := by
  sorry

end OMA.S_mo_487298
