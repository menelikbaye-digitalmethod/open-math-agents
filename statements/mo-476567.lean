import Mathlib

/-! # Under what conditions do distances from pivot points uniquely identify a point on a manifold?
https://mathoverflow.net/questions/476567

The proposed necessary lower bound, for subsets of smooth Riemannian manifolds.
-/
open scoped Manifold ContDiff
namespace OMA.S_mo_476567

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] (S : Set M) (m : ℕ) (p : Fin m → M),
    Set.InjOn (fun x : M => fun i => dist (p i) x) S → Module.finrank ℝ E + 1 ≤ m := by sorry

end OMA.S_mo_476567
