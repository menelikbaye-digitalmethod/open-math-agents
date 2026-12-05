import Mathlib

/-!
# MathOverflow 343856: Restrictions of a local diffeomorphism

Source: https://mathoverflow.net/questions/343856
Credit: @YevhenDiachenko0

The question asks to prove or disprove: if `f : M → N` is a local diffeomorphism of differentiable
manifolds and `Z ⊆ N` is a closed set such that `f` restricts to a bijection `f ⁻¹(Z) → Z`, then
there is an open neighbourhood `U` of `f ⁻¹(Z)` in `M` such that `f|_U : U → f(U)` is a
diffeomorphism.

Conventions: a differentiable manifold is a smooth (`C^∞`) manifold without boundary modelled on
`ℝ^m` (Mathlib's `IsManifold (𝓡 m) ∞`), Hausdorff and second countable, as in the usual definition.
The dimensions `m`, `n` are arbitrary natural numbers. `f|_U : U → f(U)` being a diffeomorphism is
expressed by an open set `V ⊆ N` and a smooth diffeomorphism `Φ` between the open submanifolds `U`
and `V` whose underlying map is `f` (so that necessarily `V = f(U)`).
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace OMA.S_mo_343856

theorem main : ∀ (m n : ℕ)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SecondCountableTopology N]
    (f : M → N) (Z : Set N),
    IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ f → IsClosed Z → Set.BijOn f (f ⁻¹' Z) Z →
    ∃ U : Opens M, f ⁻¹' Z ⊆ (U : Set M) ∧ ∃ V : Opens N,
      ∃ Φ : Diffeomorph (𝓡 m) (𝓡 n) U V ∞, ∀ x : U, ((Φ x : V) : N) = f x := by
  sorry

end OMA.S_mo_343856
