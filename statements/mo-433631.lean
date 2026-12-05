import Mathlib

/-!
# Theories satisfying a 'macrocosm principle'
Source: https://mathoverflow.net/questions/433631

A precise sufficient interpretation of 'canonical' for this example is a
specified relation on all models which is invariant under isomorphism.
The theory of preorders has such a macrocosm structure: embeddability.
This does not assert that the heuristic has a unique possible definition.
-/
namespace OMA.S_mo_433631
universe u

/-- All bundled set-sized models of the theory of preorders in universe `u`. -/
structure PreorderModel where
  carrier : Type u
  str : Preorder carrier

instance (P : PreorderModel.{u}) : Preorder P.carrier := P.str

/-- The macrocosm preorder exists at every universe level; its relation is
order-embeddability, is invariant under isomorphisms, and is nontrivial. -/
theorem main :
    ∃ s : Preorder PreorderModel.{u},
      (∀ P Q : PreorderModel.{u},
        s.le P Q ↔ Nonempty (P.carrier ↪o Q.carrier)) ∧
      (∀ P P' Q Q' : PreorderModel.{u},
        (P.carrier ≃o P'.carrier) → (Q.carrier ≃o Q'.carrier) →
        (s.le P Q ↔ s.le P' Q')) ∧
      (∃ P Q : PreorderModel.{u}, s.le P Q ∧ ¬ s.le Q P) := by
  sorry
end OMA.S_mo_433631
