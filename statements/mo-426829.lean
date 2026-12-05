import Mathlib

namespace OMA.S_mo_426829

def fStar {A B : Type*} (f : A → B) (S : Set A) : Set B :=
  {b | ∀ a, f a = b → a ∈ S}

theorem main :
    ∀ {A B : Type*} (f : A → B),
      (∀ (S : Set A) (T : Set B), Set.image f S ⊆ T ↔ S ⊆ Set.preimage f T) ∧
      (∀ (T : Set B) (S : Set A), Set.preimage f T ⊆ S ↔ T ⊆ fStar f S) := by
  sorry

end OMA.S_mo_426829
