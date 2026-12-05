import Mathlib

/-!
# Concrete description of “DeMorganian” open sets

Source: https://mathoverflow.net/questions/435179
Credit: @marcusbuffett
-/

namespace OMA.S_mo_435179

open scoped BigOperators

/-- The maximality condition in the question, expressed in the Heyting algebra of opens.
The list records the finite family of regular opens in a witness. -/
def DeMorganian {L : Type*} [HeytingAlgebra L] (w : L) : Prop :=
  ∀ v : L, w ≤ v →
    (∃ us : List L, (∀ u ∈ us, (uᶜ)ᶜ = u) ∧
      v ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ =
        w ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤) →
    v = w

/-- A point-free test using a single arbitrary open at a time. -/
theorem main : ∀ {L : Type*} [HeytingAlgebra L] (w : L),
    DeMorganian w ↔ ∀ a : L, ((aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w)) ≤ w := by
  sorry

end OMA.S_mo_435179
