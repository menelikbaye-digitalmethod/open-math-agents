import Mathlib
/-! # An Akbulut cork with a simple equation?
https://mathoverflow.net/questions/407275

We state the stronger obstruction using only the nonempty boundary of a cork, and the real smooth charts (two complex coordinates) of a nonsingular affine surface. Thus no smooth affine complex surface, regardless of its defining equations, can be diffeomorphic to a cork. -/
namespace OMA.S_mo_407275
open scoped Manifold ContDiff
theorem main : ∀ (C S : Type) [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C] [IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ C] [TopologicalSpace S] [ChartedSpace (Fin 2 → ℂ) S] [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S], ((modelWithCornersEuclideanHalfSpace 4).boundary C).Nonempty → ¬ Nonempty (Diffeomorph (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ, Fin 2 → ℂ) C S ∞) := by sorry
end OMA.S_mo_407275
