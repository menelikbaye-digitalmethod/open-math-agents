import Mathlib

/-!
# Products of pushouts along epimorphisms in categories with finite biproducts

Source: https://mathoverflow.net/questions/242803
Credit: @harryxo

The question asks for a class of categories in which finite products of pushouts along
epimorphisms are pushouts. The statement gives categories with finite biproducts as such
a class. The source discussion points to vector spaces as an example.

Formalization notes:
* Each index specifies a pushout of a span, and at least one arrow from its source
  is an epimorphism, as required in the question.
* A finite family is indexed by an arbitrary finite type. The biproduct represents
  the finite product by its projections, and its componentwise map is the product map.
* The conclusion says that the resulting square is a pushout in the same category.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace OMA.S_mo_242803

theorem main : ∀ (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    (J : Type w) [Finite J] (S X Y P : J → C)
    (f : ∀ j, S j ⟶ X j) (g : ∀ j, S j ⟶ Y j)
    (a : ∀ j, X j ⟶ P j) (b : ∀ j, Y j ⟶ P j),
    (∀ j, Epi (f j) ∨ Epi (g j)) →
    (∀ j, IsPushout (f j) (g j) (a j) (b j)) →
    IsPushout (biproduct.map f) (biproduct.map g) (biproduct.map a) (biproduct.map b) := by
  sorry

end OMA.S_mo_242803
