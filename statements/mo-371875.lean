import Mathlib

/-!
# Commuting maps in a composition identity

Source: https://mathoverflow.net/questions/371875

The example states that two commutation identities imply a three-factor
composition identity. The maps are functions on a common type.
-/

namespace OMA.S_mo_371875

theorem main : ∀ (X : Type) (a b c : X → X),
    b ∘ a = a ∘ b → a ∘ c = c ∘ a →
    a ∘ b ∘ c = b ∘ c ∘ a := by
  sorry

end OMA.S_mo_371875