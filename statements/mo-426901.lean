import Mathlib

/-!
# Coproducts of subobjects with initial intersection

Source: https://mathoverflow.net/questions/426901

Given two monomorphisms into the same object with initial pullback, the source
asks for additional conditions that make the induced morphism from the
coproduct monic. It requests a condition that covers vector spaces.

Formalization notes:
* The sufficient condition is that the category is preadditive. Vector spaces
  satisfy it since their morphisms are linear maps and composition is bilinear.
* Only the pullback of the two given monomorphisms and the coproduct of their
  domains are assumed to exist. The pullback is initial in the categorical sense.
* The induced morphism is `coprod.desc i j`. A disproof would exhibit a
  preadditive category and a pair with initial pullback where this map is nonmonic.
-/

namespace OMA.S_mo_426901

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C]
      (A B X : C) (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
      [HasPullback i j] [HasBinaryCoproduct A B],
      IsInitial (pullback i j) → Mono (coprod.desc i j) := by
  sorry

end OMA.S_mo_426901
