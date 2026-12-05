import Mathlib

/-!
# What kind of "skeleton" does a strict n-category admit?

Source: https://mathoverflow.net/questions/356057
Credit: @bry789123-star

The post recalls two properties of the skeleton of a 1-category: any category is
equivalent to its skeleton, and any equivalence between skeletal categories is an
isomorphism. Both are stated here: the skeleton is Mathlib's `Skeleton C` (the full
subcategory on one chosen object from each isomorphism class), and an isomorphism of
categories is a functor with a strict two-sided inverse (functor equalities). The post's
actual question, about an analogue of skeleta for strict n-categories, is not stated.
-/

namespace OMA.S_mo_356057

open CategoryTheory

universe u₁ v₁ u₂ v₂

theorem main :
    (∀ (C : Type u₁) [Category.{v₁} C], Nonempty (C ≌ Skeleton C)) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D],
      Skeletal C → Skeletal D → ∀ F : C ≌ D,
        ∃ G : D ⥤ C, F.functor ⋙ G = 𝟭 C ∧ G ⋙ F.functor = 𝟭 D) := by
  sorry

end OMA.S_mo_356057
