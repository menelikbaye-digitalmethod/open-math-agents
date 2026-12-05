import Mathlib

/-!
# MathOverflow 503272

Source: https://mathoverflow.net/questions/503272

A finite tensor category is a `k`-linear abelian monoidal category
with bilinear tensor product, finite-dimensional morphism spaces,
finite-length objects, a simple unit object, enough projectives,
finitely many isomorphism classes of simple objects, and left and
right duals for every object. Such a category is Frobenius, so it has
a stable module category, obtained by quotienting morphisms by those
that factor through a projective object.

The post asks whether this stable module category is a length
category, in the sense that every finitely presented additive functor
from its opposite to abelian groups — equivalently, every object of
its Freyd envelope — has finite length. (The post first writes
`K-mod` for the category of all additive functors, then notes that the
objects under consideration are finitely presented; the formalization
uses the Freyd envelope, i.e. the finitely presented functors, which
is the standard meaning of that claim.)
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_503272

universe u v

variable (k : Type u) [Field k] (A : Type u) [Category.{v} A]

/-- A morphism factors through a projective object. -/
def FactorsThroughProjective [HasZeroMorphisms A] {X Y : A} (f : X ⟶ Y) : Prop :=
  ∃ (P : A), Projective P ∧ ∃ (g : X ⟶ P) (h : P ⟶ Y), f = g ≫ h

/-- An additive functor `Aᵒᵖ ⥤+ Ab` vanishes on morphisms that factor
through a projective, so it descends to the stable module category. -/
def VanishesOnProjectiveMaps [Preadditive A] (F : Aᵒᵖ ⥤+ Ab) : Prop :=
  ∀ {X Y : A} (f : X ⟶ Y),
    FactorsThroughProjective A f → F.obj.map (Quiver.Hom.op f) = 0

/-- The representable functor `U ↦ (U ⟶ X)`, valued in abelian groups. -/
noncomputable def homFunctor [Preadditive A] (X : A) : Aᵒᵖ ⥤ Ab where
  obj U := AddCommGrpCat.of (U.unop ⟶ X)
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun g : U.unop ⟶ X => f.unop ≫ g
      map_zero' := by simp
      map_add' := by simp }
  map_id U := by
    ext g
    simp
  map_comp {U V W} f g := by
    ext h
    simp [Category.assoc]

/-- A functor is finitely presented when it is a cokernel of a morphism
between finite coproducts of representable functors. -/
def IsFinitelyPresented [Preadditive A] [HasFiniteCoproducts (Aᵒᵖ ⥤ Ab)]
    (F : Aᵒᵖ ⥤+ Ab) : Prop :=
  ∃ (n m : ℕ) (X : Fin n → A) (Y : Fin m → A)
    (φ : (∐ fun i => homFunctor A (X i)) ⟶ (∐ fun j => homFunctor A (Y j))),
      Nonempty (F.obj ≅ cokernel φ)

/-- Finite length as an object of a well-powered abelian category:
both a Noetherian and an Artinian object. -/
def IsFiniteLengthObject {C : Type*} [Category C] (X : C) : Prop :=
  IsNoetherianObject X ∧ IsArtinianObject X

/-- A `k`-linear abelian monoidal category is a finite tensor category
in the sense of the post. -/
def IsFiniteTensorCategory
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [EnoughProjectives A] [RigidCategory A] : Prop :=
  (∀ (X Y : A), Module.Finite k (X ⟶ Y)) ∧
    (∀ (X : A), IsFiniteLengthObject X) ∧
      Simple (MonoidalCategoryStruct.tensorUnit A) ∧
        ∃ (ι : Type u), Finite ι ∧ ∃ (S : ι → A),
          (∀ i, Simple (S i)) ∧
            ∀ (X : A), Simple X → ∃ i, Nonempty (X ≅ S i)

/-- Is the stable module category of a finite tensor category a length
category? That is, does every finitely presented additive functor on
it have finite length? -/
theorem main :
    ∀ (k : Type u) [Field k] (A : Type u) [Category.{v} A] [Abelian A]
      [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
      [MonoidalLinear k A] [EnoughProjectives A] [RigidCategory A]
      [HasFiniteCoproducts (Aᵒᵖ ⥤ Ab)],
      IsFiniteTensorCategory k A →
        ∀ (F : Aᵒᵖ ⥤+ Ab),
          VanishesOnProjectiveMaps A F →
            IsFinitelyPresented A F →
              IsFiniteLengthObject F := by
  sorry

end OMA.S_mo_503272
