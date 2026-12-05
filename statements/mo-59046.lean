import Mathlib

/-!
# Flipping a punctured large exotic four-space

The question calls the open complement of a compact, topologically embedded closed
four-ball an end. A flip exchanges approach to that removed ball and escape to
infinity. Its smoothness is required only on the open complement.

Source: https://mathoverflow.net/questions/59046
-/

namespace OMA.S_mo_59046

open Set
open scoped Manifold ContDiff

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A smooth embedding from a compact four-manifold with boundary into a
boundaryless smooth four-manifold. Injectivity of the tangent map includes
boundary points. -/
def embedsSmoothly {K M : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
    [TopologicalSpace M] [ChartedSpace E4 M] (j : K → M) : Prop :=
  Topology.IsEmbedding j ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ j ∧
    ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) j x)

/-- Both directions of the exchange between the deleted ball and infinity. -/
def exchangesEnds {M : Type*} [TopologicalSpace M] (D : Set M) (f : M → M) : Prop :=
  (∀ U : Set M, IsOpen U → D ⊆ U → ∃ C : Set M, IsCompact C ∧
    ∀ x ∉ C, x ∈ Dᶜ → f x ∈ U) ∧
  (∀ C : Set M, IsCompact C → ∃ U : Set M, IsOpen U ∧ D ⊆ U ∧
    ∀ x ∈ U ∩ Dᶜ, f x ∉ C)

/-- The ambient functions represent inverse diffeomorphisms on the open
exterior. Their values on the removed set are immaterial. -/
def hasFlip {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] (D : Set M) : Prop :=
  ∃ f g : M → M, MapsTo f Dᶜ Dᶜ ∧ MapsTo g Dᶜ Dᶜ ∧
    LeftInvOn g f Dᶜ ∧ LeftInvOn f g Dᶜ ∧
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ f Dᶜ ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ g Dᶜ ∧
    exchangesEnds D f

/-- Existence of a large exotic four-space with a flippable exterior. The
compact smooth submanifold is a witness to largeness. -/
theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E4 M) (_ : IsManifold (𝓡 4) ∞ M),
      Nonempty (M ≃ₜ E4) ∧
      ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
        (_ : SecondCountableTopology K) (_ : ChartedSpace (EuclideanHalfSpace 4) K)
        (_ : IsManifold (𝓡∂ 4) ∞ K) (j : K → M)
        (d : Metric.closedBall (0 : E4) 1 → M),
        embedsSmoothly j ∧ (¬ ∃ e : K → E4, embedsSmoothly e) ∧
        Topology.IsEmbedding d ∧ range j ⊆ range d ∧ hasFlip (range d) := by
  sorry

end OMA.S_mo_59046
