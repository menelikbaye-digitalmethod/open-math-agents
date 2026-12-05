import Mathlib

/-!
# Preadditive categories and additive functors

Source: https://mathoverflow.net/questions/334438

Ting-Hao Ou asks whether preadditive categories, with additive functors as
morphisms, form a category. This is the second question in the post.

Formalization notes:
* At fixed object and morphism universe levels, an object bundles a small
  category and its preadditive structure.
* A hom type is Mathlib's `AdditiveFunctor` type. The identity and composition
  use the ordinary identity and composite of functors.
* `main` asks whether these data satisfy the category laws by asking for
  a category structure with the specified hom types and operations.
-/

open CategoryTheory

namespace OMA.S_mo_334438

universe v u

structure PreadditiveCategory where
  carrier : Type u
  category : Category.{v} carrier
  preadditive : @Preadditive carrier category

instance (C : PreadditiveCategory.{v, u}) : Category.{v} C.carrier :=
  C.category

instance (C : PreadditiveCategory.{v, u}) : Preadditive C.carrier :=
  C.preadditive

def additiveCategoryStruct : CategoryStruct.{max u v} (PreadditiveCategory.{v, u}) where
  Hom C D := AdditiveFunctor C.carrier D.carrier
  id C := AdditiveFunctor.of (𝟭 C.carrier)
  comp F G := AdditiveFunctor.of (F.obj ⋙ G.obj)

theorem main : ∃ category : Category.{max u v} (PreadditiveCategory.{v, u}),
    category.toCategoryStruct = additiveCategoryStruct := by
  sorry

end OMA.S_mo_334438
