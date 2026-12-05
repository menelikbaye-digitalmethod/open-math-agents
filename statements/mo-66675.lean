import Mathlib

/-!
# Are these notions of group object with weak inverses equivalent?

Source: https://mathoverflow.net/questions/66675
Credit: @futurum-dev

Question (MathOverflow 66675). Let `C` be a category with finite products, `S : C ⥤ D` a
product-preserving faithful functor to a category `D` with finite products, and `G ∈ C` a
monoid object. A `D`-virtual group object in `C` is a monoid object `G` together with a
morphism `inv : S(G) ⟶ S(G)` making `S(G)` a group object in `D` with `inv` as the inverse.
Given an endofunctor `F : C ⥤ C` with a natural isomorphism `α : F ⋙ S ≅ S`, an
`(F, D)`-virtual group object in `C` is a monoid object `G` together with a morphism
`i : G ⟶ F(G)` such that `S(i)` (identified via `α` with an endomorphism of `S(G)`) makes
`S(G)` a group object in `D`. The question asks whether every `D`-virtual group object is an
`(F, D)`-virtual group object for some such `F`.

`main` states the negative answer: there exist locally small categories `C` and `D` with finite
products, a faithful finite-product-preserving functor `S : C ⥤ D`, and a monoid object `G`
in `C` that is a `D`-virtual group object, yet for no endofunctor `F : C ⥤ C` with
`F ⋙ S ≅ S` is `G` an `(F, D)`-virtual group object.
-/

namespace OMA.S_mo_66675

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory

/-- A morphism `inv : X ⟶ X` is the group inverse for a monoid object `X` in a Cartesian
monoidal category `D` if it satisfies the left and right inverse laws. -/
def IsGroupInverse {D : Type 1} [LargeCategory D] [CartesianMonoidalCategory D]
    (X : D) [MonObj X] (inv : X ⟶ X) : Prop :=
  lift inv (𝟙 X) ≫ MonObj.mul = toUnit X ≫ MonObj.one ∧
  lift (𝟙 X) inv ≫ MonObj.mul = toUnit X ≫ MonObj.one

/-- `G` is a `D`-virtual group object in `C` along a finite-product-preserving functor
`S : C ⥤ D` when `S.obj G` (with its induced monoid object structure) admits a group inverse
in `D`. -/
def IsDVirtualGroupObject {C D : Type 1} [LargeCategory C] [CartesianMonoidalCategory C]
    [LargeCategory D] [CartesianMonoidalCategory D]
    (S : C ⥤ D) [PreservesFiniteProducts S] (G : C) [MonObj G] : Prop :=
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  letI : MonObj (S.obj G) := S.monObjObj G
  ∃ inv : S.obj G ⟶ S.obj G, IsGroupInverse (S.obj G) inv

/-- `G` is an `(F, D)`-virtual group object in `C` for `F : C ⥤ C` and `α : F ⋙ S ≅ S` when
there is a morphism `i : G ⟶ F.obj G` whose image under `S`, composed with `α.hom.app G`, is
a group inverse for `S.obj G` in `D`. -/
def IsFDVirtualGroupObject {C D : Type 1} [LargeCategory C] [CartesianMonoidalCategory C]
    [LargeCategory D] [CartesianMonoidalCategory D]
    (S : C ⥤ D) [PreservesFiniteProducts S] (F : C ⥤ C) (α : F ⋙ S ≅ S)
    (G : C) [MonObj G] : Prop :=
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  letI : MonObj (S.obj G) := S.monObjObj G
  ∃ i : G ⟶ F.obj G, IsGroupInverse (S.obj G) (S.map i ≫ α.hom.app G)

theorem main :
    ¬ ∀ (C D : Type 1) [LargeCategory C] [CartesianMonoidalCategory C]
        [LargeCategory D] [CartesianMonoidalCategory D]
        (S : C ⥤ D) [S.Faithful] [PreservesFiniteProducts S]
        (G : C) [MonObj G],
      IsDVirtualGroupObject S G →
        ∃ (F : C ⥤ C) (α : F ⋙ S ≅ S), IsFDVirtualGroupObject S F α G := by
  sorry

end OMA.S_mo_66675
