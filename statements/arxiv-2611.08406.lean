import Mathlib

namespace OMA.S_arxiv_2611_08406

open Manifold
open scoped Manifold ContDiff BigOperators

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))
abbrev Matrices (n : ℕ) := Fin (n + 1) → Fin (n + 1) → ℂ

/-- The rank-one orthogonal projections onto complex lines in dimension n + 1. -/
def projectiveProjections (n : ℕ) : Set (Matrices n) :=
  {P | ∃ v : Fin (n + 1) → ℂ, (∑ i, ‖v i‖ ^ 2) = 1 ∧
    P = fun i j => v i * (star (v j))}

/-- A compact smooth manifold has the standard smooth type when it parametrizes
the projective projection manifold by a smooth injective immersion. -/
def HasStandardSmoothType (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] : Prop :=
  ∃ f : M → Matrices n, ContMDiff (𝓡 (2 * n)) (𝓘(ℝ, Matrices n)) ∞ f ∧
    Function.Injective f ∧ Set.range f = projectiveProjections n ∧
    ∀ x, Function.Injective (mfderiv (𝓡 (2 * n)) (𝓘(ℝ, Matrices n)) f x)

theorem main :
    ∀ n : ℕ, 3 < n →
      ∃ (M : Type) (top : TopologicalSpace M),
        letI : TopologicalSpace M := top
        ∃ charts : ChartedSpace (Model n) M,
          letI : ChartedSpace (Model n) M := charts
          IsManifold (𝓡 (2 * n)) ∞ M ∧ Nonempty (M ≃ₜ ↥(projectiveProjections n)) ∧
            ¬ HasStandardSmoothType n M := by
  sorry

end OMA.S_arxiv_2611_08406
