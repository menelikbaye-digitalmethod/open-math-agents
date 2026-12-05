import Mathlib

/-!
# Separating submanifolds in Euclidean space

Source: https://mathoverflow.net/questions/310343 (Juan Ahtziri González Lemus, 2018-09-11; CC BY-SA).
Credit: @Toolbloxindex

Let $M\subset\mathbb{R}^n$ be an embedded smooth submanifold. If M is diffeomorphic to $\mathbb{R}^{n-1}$ and $\mathbb{R}^n\smallsetminus M$ has two components, then must the components be diffeomorphic to $\mathbb{R}^n$?

Conventions: The ambient dimension is $n=d+1$ for $d\in\mathbb{N}$, and $\mathbb{R}^k$ is `EuclideanSpace ℝ (Fin k)` with its standard smooth structure. The submanifold and its stated diffeomorphism are represented together by a `Manifold.IsSmoothEmbedding` from $\mathbb{R}^d$ with range $M$. Components are connected components in the complement with its subspace topology. Their set has `Set.encard` equal to two. Each component in the conclusion has the ambient open-subset smooth structure through `TopologicalSpace.Opens`, and `Diffeomorph` expresses the diffeomorphism. The regularity `∞` means smooth in both uses.

Not stated here: The question comment's homeomorphic variant and the cited hyperplane unknotting result.
-/

namespace OMA.S_mo_310343

open scoped ContDiff Manifold

/-- The standard real Euclidean space of dimension `d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An embedded smooth hypersurface parametrized by the entire Euclidean space of dimension `d`. -/
def IsEuclideanHypersurface {d : ℕ} (M : Set (Euclidean (d + 1))) : Prop :=
  ∃ f : Euclidean d → Euclidean (d + 1),
    Manifold.IsSmoothEmbedding (𝓘(ℝ, Euclidean d)) (𝓘(ℝ, Euclidean (d + 1))) ∞ f ∧
      Set.range f = M

/-- The connected components of the complement, each recorded as a subset of the ambient space. -/
def ComplementComponents {n : ℕ} (M : Set (Euclidean n)) : Set (Set (Euclidean n)) :=
  {C | ∃ x ∈ Mᶜ, connectedComponentIn Mᶜ x = C}

/-- A subset with the ambient open-subset smooth structure that is diffeomorphic to the entire ambient space. -/
def IsDiffeomorphicToEuclidean {n : ℕ} (C : Set (Euclidean n)) : Prop :=
  ∃ U : TopologicalSpace.Opens (Euclidean n),
    (U : Set (Euclidean n)) = C ∧
      Nonempty (Diffeomorph (𝓘(ℝ, Euclidean n)) (𝓘(ℝ, Euclidean n)) (↥U) (Euclidean n) ∞)

theorem main :
    ∀ (d : ℕ) (M : Set (Euclidean (d + 1))),
      (IsEuclideanHypersurface M → ((ComplementComponents M).encard = 2 →
        ∀ C : Set (Euclidean (d + 1)),
          (C ∈ ComplementComponents M → IsDiffeomorphicToEuclidean C))) := by
  sorry

end OMA.S_mo_310343
