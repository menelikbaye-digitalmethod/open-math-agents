import Mathlib

/-!
# Reconstruction of connected T₂-spaces

Source: https://mathoverflow.net/questions/511982
Credit: @huddster2000

The question (Dominic van der Zypen): let `(X₀, τ₀)` and `(X₁, τ₁)` be connected Hausdorff
spaces such that there is a bijection `φ : X₀ → X₁` of the ground sets with `X₀ \ {x}`
homeomorphic to `X₁ \ {φ x}` for every `x ∈ X₀`. Does this imply that `X₀` and `X₁` are
homeomorphic?

Conventions:
* Connected is Mathlib `ConnectedSpace`, Hausdorff is `T2Space`. The punctured spaces carry the
  subspace topology. The bijection `φ` is only a bijection of sets; it is not assumed to be
  continuous or to induce the homeomorphisms (the asker confirms this in a comment).
* The source asks a yes/no question; `main` states the affirmative answer, and a disproof
  answers no.
-/

namespace OMA.S_mo_511982

/-- Connected Hausdorff spaces with homeomorphic point-deleted subspaces along a bijection are
homeomorphic. -/
theorem main :
    ∀ (X₀ X₁ : Type) [TopologicalSpace X₀] [TopologicalSpace X₁]
      [ConnectedSpace X₀] [ConnectedSpace X₁] [T2Space X₀] [T2Space X₁] (φ : X₀ ≃ X₁),
      (∀ x : X₀, Nonempty (({x}ᶜ : Set X₀) ≃ₜ ({φ x}ᶜ : Set X₁))) →
        Nonempty (X₀ ≃ₜ X₁) := by
  sorry

end OMA.S_mo_511982
