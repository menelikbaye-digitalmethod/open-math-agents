import Mathlib

/-!
# Is every weakly Lindelöf Banach space a D-space?

Source: https://mathoverflow.net/questions/288615 (Santi Spadaro, CC BY-SA 3.0).
Credit: @jeremyfo

The source: an open neighbourhood assignment for a topological space `(X, τ)` is a map
`U : X → τ` such that `x ∈ U(x)` for every `x ∈ X`. A space `X` is called a D-space if for
every open neighbourhood assignment `U` there is a closed discrete set `D ⊆ X` such that
`X = ⋃ {U(x) : x ∈ D}`. Is every Banach space which is Lindelöf in its weak topology a
D-space (in its weak topology)?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The scalar field is not named in the source. `main` quantifies over real and complex Banach
  spaces.
* The Banach space with its weak topology is Mathlib's `WeakSpace 𝕜 E`.
* A closed discrete set is a closed set whose subspace topology is discrete.
-/

namespace OMA.S_mo_288615

universe u

/-- A D-space: for every open neighbourhood assignment `U` there is a closed discrete set `D`
such that the sets `U x`, `x ∈ D`, cover the space. -/
def IsDSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : X → Set X, (∀ x, IsOpen (U x) ∧ x ∈ U x) →
    ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ (⋃ x ∈ D, U x) = Set.univ

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E],
      LindelofSpace (WeakSpace 𝕜 E) → IsDSpace (WeakSpace 𝕜 E) := by
  sorry

end OMA.S_mo_288615
