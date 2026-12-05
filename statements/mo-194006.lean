import Mathlib

/-!
# Strong base-orderability in a three-element uniform matroid
The question defines strong base-orderability. For the uniform matroid of
rank two on three elements, every two bases admit a bijection satisfying
the stated exchange condition for every subset. The bijection is given as
a permutation of the three-element ground set.

Source: https://mathoverflow.net/questions/194006
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_194006

theorem main : ∀ B₁ B₂ : Finset (Fin 3), B₁.card = 2 → B₂.card = 2 →
    ∃ f : Equiv.Perm (Fin 3), B₁.image f = B₂ ∧
      ∀ X : Finset (Fin 3), X ⊆ B₁ → ((B₁ \ X) ∪ X.image f).card = 2 := by sorry

end OMA.S_mo_194006