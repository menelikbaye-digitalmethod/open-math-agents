import Mathlib

/-! # Generalizations of Sard-Smale Theorem
Source: https://mathoverflow.net/questions/357778

Test whether the residual-regular-values conclusion survives dropping source
separability, already for smooth maps from zero-dimensional real manifolds to
ℝ. Such maps have Fredholm differential of index −1 everywhere.
-/

open scoped Manifold ContDiff
open Filter

namespace OMA.S_mo_357778

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Fin 0 → ℝ) M] [IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ M]
      (f : M → ℝ),
      ContMDiff (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) ∞ f →
      {y : ℝ | ∀ x : M, f x = y →
        Function.Surjective (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) f x)} ∈ residual ℝ := by
  sorry

end OMA.S_mo_357778
