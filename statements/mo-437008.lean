import Mathlib

/-!
# Automorphic Banach spaces

Source: https://mathoverflow.net/questions/437008/automorphic-banach-spaces
Credit: @ihor-sokoliuk

The question is attributed to Anatolij Plichko in the Lviv Scottish Book,
volume 3, page 39. As the author clarifies in the comments, an automorphism
of a subspace has that same subspace as both its domain and its range.
Infinite codimension means the quotient is infinite dimensional. On the
discrete space of natural numbers, vanishing at infinity means tending to
zero, so the continuous functions vanishing at infinity give the usual c₀.
The scalar field parameter includes both the real and complex readings.
-/

open scoped ZeroAtInfty

namespace OMA.S_mo_437008

/-- Every automorphism of a closed subspace of infinite codimension
extends to an automorphism of the ambient space. -/
def ExtendsSubspaceAutomorphisms (𝕜 : Type*) [RCLike 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 (X ⧸ Y) →
    ∀ e : Y ≃L[𝕜] Y, ∃ E : X ≃L[𝕜] X, ∀ y : Y, E (y : X) = (e y : X)

/-- Must a separable infinite-dimensional Banach space with this extension
property be linearly homeomorphic to c₀ or ℓ²? -/
theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
    ¬ FiniteDimensional 𝕜 X → ExtendsSubspaceAutomorphisms 𝕜 X →
      Nonempty (X ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (X ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  sorry

end OMA.S_mo_437008
