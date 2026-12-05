import Mathlib

/-!
# Is there a homogeneous compactum where non-empty G_δs have non-empty interior?

Source: https://mathoverflow.net/questions/331288 (Santi Spadaro, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a space `X` is called an almost P-space if `Int(G) ≠ ∅` for every non-empty `G_δ`
subset `G ⊆ X`. QUESTION: is there an infinite compact Hausdorff homogeneous almost P-space?

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Homogeneous has its usual meaning: for any two points there is a homeomorphism of the space
  onto itself taking the first point to the second.
* A `G_δ` subset is Mathlib's `IsGδ`: an intersection of countably many open sets.
* The space is taken in `Type`. The properties involved are invariant under homeomorphism.
-/

namespace OMA.S_mo_331288

/-- `X` is an almost P-space: every nonempty `G_δ` subset has nonempty interior. -/
def IsAlmostPSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∀ G : Set X, IsGδ G → G.Nonempty → (interior G).Nonempty

/-- `X` is homogeneous: any point can be moved to any other by a homeomorphism of `X`. -/
def IsHomogeneous (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ h : X ≃ₜ X, h x = y

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Infinite X ∧ CompactSpace X ∧ T2Space X ∧ IsHomogeneous X ∧ IsAlmostPSpace X := by
  sorry

end OMA.S_mo_331288
