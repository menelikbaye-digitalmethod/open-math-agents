import Mathlib

/-!
# Questions about Deligne's tensor product of abelian categories

Source: https://mathoverflow.net/questions/345471
Credit: @pankajarm

What is stated:
Refutation of Question 1: the canonical functor `⊠ : A × B ⥤ A ⊠ B` into
Deligne's tensor product of two abelian categories is NOT essentially
surjective in general. We show that there exist abelian categories `A`, `B`,
`D` and a functor `T : A × B ⥤ D` satisfying the full universal property of
Deligne's tensor product (for every abelian category `E` and every bi-additive
functor `F : A × B ⥤ E` right exact in each variable, there exists an additive
right-exact functor `G : D ⥤ E` with `T ⋙ G ≅ F`, unique up to unique natural
isomorphism compatible with the comparison isomorphisms), such that `T` is not
essentially surjective.

Reading choices:
- Abelian categories are modeled as Mathlib `LargeCategory` types (`Type 1`)
  equipped with `CategoryTheory.Abelian` (which includes `AddCommGrpCat.{0}`,
  `ModuleCat.{0} R`, and `FGModuleCat.{0} k`).
- Right exactness of an additive functor between abelian categories is modeled
  as `PreservesFiniteColimits`, which is equivalent to preserving cokernels
  and finite coproducts.
- A functor `F : A × B ⥤ E` is bi-additive and right exact in each variable
  (`IsBiAdditiveRightExact F`) when for every `X : A` the partial functor
  `fixLeft F X : B ⥤ E` is additive and preserves finite colimits, and for
  every `Y : B` the partial functor `fixRight F Y : A ⥤ E` is additive and
  preserves finite colimits.
- Essential surjectivity is Mathlib's `CategoryTheory.Functor.EssSurj`.

Asks left out:
- Question 2 (existence and description of `A ⊠ B` for finite-type commutative
  group schemes and its opposite category, which the posted answer leaves
  unanswered).
- Question 3 (dual construction for bi-left-exact functors via opposite
  categories).

How it is settled:
Disproved directly by taking `A = B = (Discrete Bool ⥤ FGModuleCat (ZMod 2))`
(pairs of finite-dimensional `𝔽₂`-vector spaces) and
`D = (Discrete (Bool × Bool) ⥤ FGModuleCat (ZMod 2))` (4-tuples of
finite-dimensional `𝔽₂`-vector spaces), with `T(X, Y)(i, j) = X(i) ⊗ Y(j)`.
Because `D` is semisimple over `𝔽₂` with simple objects `T(Pᵢ, Pⱼ)`, every
object decomposes into a finite biproduct of `T(Pᵢ, Pⱼ)` and every morphism
has a split cokernel; this yields the full Deligne universal property for `T`.
However, the object `Z ∈ D` with `Z(false, false) = Z(true, true) = 𝔽₂` and
`Z(false, true) = Z(true, false) = 0` cannot be isomorphic to `T(X, Y)`, since
comparing `𝔽₂`-dimensions would force `dim X(false) = dim Y(true) = 1` yet
`dim X(false) * dim Y(true) = 0`.
-/

namespace OMA.S_mo_345471

open CategoryTheory CategoryTheory.Limits

def fixLeft {A B E : Type 1} [LargeCategory A] [LargeCategory B] [LargeCategory E]
    (F : A × B ⥤ E) (X : A) : B ⥤ E where
  obj Y := F.obj (X, Y)
  map {Y₁ Y₂} g := F.map ((𝟙 X, g) : (X, Y₁) ⟶ (X, Y₂))
  map_id Y := by
    change F.map (𝟙 (X, Y)) = 𝟙 (F.obj (X, Y))
    exact F.map_id (X, Y)
  map_comp {Y₁ Y₂ Y₃} g₁ g₂ := by
    let a : (X, Y₁) ⟶ (X, Y₂) := (𝟙 X, g₁)
    let b : (X, Y₂) ⟶ (X, Y₃) := (𝟙 X, g₂)
    have h : ((𝟙 X, g₁ ≫ g₂) : (X, Y₁) ⟶ (X, Y₃)) = a ≫ b := by
      change (𝟙 X, g₁ ≫ g₂) = (𝟙 X ≫ 𝟙 X, g₁ ≫ g₂)
      rw [Category.id_comp]
    rw [h, F.map_comp]

def fixRight {A B E : Type 1} [LargeCategory A] [LargeCategory B] [LargeCategory E]
    (F : A × B ⥤ E) (Y : B) : A ⥤ E where
  obj X := F.obj (X, Y)
  map {X₁ X₂} f := F.map ((f, 𝟙 Y) : (X₁, Y) ⟶ (X₂, Y))
  map_id X := by
    change F.map (𝟙 (X, Y)) = 𝟙 (F.obj (X, Y))
    exact F.map_id (X, Y)
  map_comp {X₁ X₂ X₃} f₁ f₂ := by
    let a : (X₁, Y) ⟶ (X₂, Y) := (f₁, 𝟙 Y)
    let b : (X₂, Y) ⟶ (X₃, Y) := (f₂, 𝟙 Y)
    have h : ((f₁ ≫ f₂, 𝟙 Y) : (X₁, Y) ⟶ (X₃, Y)) = a ≫ b := by
      change (f₁ ≫ f₂, 𝟙 Y) = (f₁ ≫ f₂, 𝟙 Y ≫ 𝟙 Y)
      rw [Category.id_comp]
    rw [h, F.map_comp]

def IsBiAdditiveRightExact {A B E : Type 1}
    [LargeCategory A] [LargeCategory B] [LargeCategory E]
    [Abelian A] [Abelian B] [Abelian E]
    (F : A × B ⥤ E) : Prop :=
  (∀ X : A, (fixLeft F X).Additive ∧ PreservesFiniteColimits (fixLeft F X)) ∧
  (∀ Y : B, (fixRight F Y).Additive ∧ PreservesFiniteColimits (fixRight F Y))

def IsDeligneTensorProduct {A B D : Type 1}
    [LargeCategory A] [LargeCategory B] [LargeCategory D]
    [Abelian A] [Abelian B] [Abelian D]
    (T : A × B ⥤ D) : Prop :=
  IsBiAdditiveRightExact T ∧
    ∀ (E : Type 1) [LargeCategory E] [Abelian E] (F : A × B ⥤ E),
      IsBiAdditiveRightExact F →
        (∃ (G : D ⥤ E), G.Additive ∧ PreservesFiniteColimits G ∧ Nonempty (T ⋙ G ≅ F)) ∧
        (∀ (G₁ G₂ : D ⥤ E) [G₁.Additive] [G₂.Additive]
          [PreservesFiniteColimits G₁] [PreservesFiniteColimits G₂]
          (e₁ : T ⋙ G₁ ≅ F) (e₂ : T ⋙ G₂ ≅ F),
          ∃! (η : G₁ ≅ G₂), Functor.whiskerLeft T η.hom ≫ e₂.hom = e₁.hom)

theorem main :
    ∃ (A B D : Type 1) (_ : LargeCategory A) (_ : LargeCategory B) (_ : LargeCategory D)
      (_ : Abelian A) (_ : Abelian B) (_ : Abelian D)
      (T : A × B ⥤ D),
      IsDeligneTensorProduct T ∧ ¬ T.EssSurj := by
  sorry

end OMA.S_mo_345471
