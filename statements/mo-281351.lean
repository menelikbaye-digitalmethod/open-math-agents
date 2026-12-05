import Mathlib

/-!
# About quotient of categories and free categories

Source: https://mathoverflow.net/questions/281351
Credit: @harryxo

For an adjunction with faithful right adjoint and an epimorphism from the
image of an object under the right adjoint, the question asks when the
covariant functor of admissible morphisms out of that object is representable.

Formalization notes:
* We write the adjunction as `F : C ⥤ D` and `U : D ⥤ C`. The factorization
  in the question forces the domain of `q` to be `U.obj B` for `B : D`.
* A morphism `h : B ⟶ X` is admissible when `U.map h` factors through `q`.
  The factor is unique since `q` is epi.
* Representability of this covariant functor is expressed by a universal
  admissible morphism `p : B ⟶ P`. The morphisms from `P` to any `X`
  correspond naturally to the admissible morphisms from `B` to `X`.
* The criterion in `main` is existence of the pushout of the counit at
  `B` along `F.map q`. A disproof would exhibit a difference between
  representability and existence of this pushout.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_281351

universe u u' v v'

/-- A morphism is admissible when its image under the right adjoint factors through `q`. -/
def Admissible {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    (U : D ⥤ C) {B X : D} {I : C} (q : U.obj B ⟶ I) (h : B ⟶ X) : Prop :=
  ∃ k : I ⟶ U.obj X, q ≫ k = U.map h

theorem main : ∀ {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ D} {U : D ⥤ C} [U.Faithful] (adj : F ⊣ U)
    {B : D} {I : C} (q : U.obj B ⟶ I) [Epi q],
    (∃ (P : D) (p : B ⟶ P), Admissible U q p ∧
      ∀ (X : D) (h : B ⟶ X), Admissible U q h → ∃! d : P ⟶ X, p ≫ d = h) ↔
      HasPushout (adj.counit.app B) (F.map q) := by
  sorry

end OMA.S_mo_281351
