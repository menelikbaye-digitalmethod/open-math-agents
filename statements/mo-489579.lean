import Mathlib

/-!
# When does the softening of a reflector by a factorization system determine a reflector?
Source: https://mathoverflow.net/questions/489579
Credit: @pankajarm

What is stated:
For any 1-category C equipped with an idempotent monad M and an orthogonal
factorization system F = (L, R), let M^F : C ⥤ C with unit l : 1_C ⟶ M^F be the
pointed endofunctor obtained by factoring the unit of M via F. If either of the
two arising natural transformations M^F ⟶ M^F ⋙ M^F (namely l_{M^F X} or M^F(l_X)
for every X) is an isomorphism, then (M^F, l) extends to an idempotent monad on C.

Reading choices:
We formalize the (1, 1)-category case, which the asker explicitly invites as useful
alongside the (infinity, 1) case. An idempotent monad is a CategoryTheory.Monad
whose multiplication components are isomorphisms. Because a pointed endofunctor
(M^F, l) has two canonical maps M^F ⟶ M^F ⋙ M^F (l_{M^F X} and M^F(l_X)), we
allow either one to be an isomorphism in the hypothesis. We fix universe level 0
for objects and morphisms so the theorem has a monomorphic type.

Asks left out:
The (infinity, 1)-category version, the open-ended search for general conditions on
M and F guaranteeing that M^F is an idempotent monad, and literature references.

How it is settled:
Proved affirmatively. Even without using idempotence of M, the monad unit axioms
give a retraction r~_X = M(r_X) ≫ mu_X of M(l_X) satisfying eta_{M^F X} ≫ r~_X = r_X.
If either l_{M^F X} or M^F(l_X) is an isomorphism, comparing it with the other
yields an endomorphism of M^F X that fills the lifting square for l_X against r_X;
unique orthogonality forces l_{M^F X} = M^F(l_X), and their common inverse supplies
the idempotent monad multiplication.
-/

namespace OMA.S_mo_489579

open CategoryTheory

/-- An orthogonal factorization system (L, R) on a category C. -/
structure OrthogonalFactorizationSystem (C : Type) [Category.{0} C] where
  L : MorphismProperty C
  R : MorphismProperty C
  hasFactorization : MorphismProperty.HasFactorization L R
  L_respectsIso : L.RespectsIso
  R_respectsIso : R.RespectsIso
  L_mult : L.IsMultiplicative
  R_mult : R.IsMultiplicative
  uniqueLift :
    ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), L i → R p →
      ∀ (f : A ⟶ X) (g : B ⟶ Y), i ≫ g = f ≫ p →
        ∃! h : B ⟶ X, i ≫ h = f ∧ h ≫ p = g

/-- A monad is idempotent when every component of its multiplication is an isomorphism. -/
def IsIdempotentMonad {C : Type} [Category.{0} C] (T : CategoryTheory.Monad C) : Prop :=
  ∀ X : C, IsIso (T.μ.app X)

/-- An idempotent monad structure extending a given pointed endofunctor (T, η). -/
structure IdempotentMonadOn {C : Type} [Category.{0} C]
    (T : C ⥤ C) (η : 𝟭 C ⟶ T) where
  μ : T ⋙ T ⟶ T
  assoc : ∀ X : C, T.map (μ.app X) ≫ μ.app X = μ.app (T.obj X) ≫ μ.app X
  left_unit : ∀ X : C, η.app (T.obj X) ≫ μ.app X = 𝟙 (T.obj X)
  right_unit : ∀ X : C, T.map (η.app X) ≫ μ.app X = 𝟙 (T.obj X)
  idempotent : ∀ X : C, IsIso (μ.app X)

/-- Chosen F-factorization of the unit component M.η.app X. -/
noncomputable def unitFac {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    MorphismProperty.MapFactorizationData F.L F.R (M.η.app X) :=
  (F.hasFactorization.nonempty_mapFactorizationData (M.η.app X)).some

/-- Object part of the softened endofunctor M^F. -/
noncomputable abbrev softenedObj {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) : C :=
  (unitFac M F X).Z

/-- Left factor of M.η.app X (the unit component of M^F). -/
noncomputable abbrev softenedUnitApp {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    X ⟶ softenedObj M F X :=
  (unitFac M F X).i

/-- Right factor of M.η.app X. -/
noncomputable abbrev softenedRightApp {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    softenedObj M F X ⟶ M.obj X :=
  (unitFac M F X).p

/-- Morphism part of M^F, defined via the unique orthogonal lift. -/
noncomputable def softenedMap {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C)
    {X Y : C} (f : X ⟶ Y) :
    softenedObj M F X ⟶ softenedObj M F Y :=
  Classical.choose <|
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

/-- The softened endofunctor M^F : C ⥤ C. -/
noncomputable def softenedFunctor {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) : C ⥤ C where
  obj := softenedObj M F
  map := softenedMap M F
  map_id X := by
    have huniq := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X)
      (unitFac M F X).hi (unitFac M F X).hp
      (𝟙 X ≫ softenedUnitApp M F X) (softenedRightApp M F X ≫ M.map (𝟙 X)) (by
        simp)
    have hspec : softenedUnitApp M F X ≫ softenedMap M F (𝟙 X) = 𝟙 X ≫ softenedUnitApp M F X ∧
        softenedMap M F (𝟙 X) ≫ softenedRightApp M F X = softenedRightApp M F X ≫ M.map (𝟙 X) :=
      Classical.choose_spec huniq.exists
    have hid : softenedUnitApp M F X ≫ 𝟙 (softenedObj M F X) = 𝟙 X ≫ softenedUnitApp M F X ∧
        𝟙 (softenedObj M F X) ≫ softenedRightApp M F X = softenedRightApp M F X ≫ M.map (𝟙 X) := by
      simp
    exact huniq.unique hspec hid
  map_comp {X Y Z} f g := by
    have hf : softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
        softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
      Classical.choose_spec
        (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
          (unitFac M F X).hi (unitFac M F Y).hp
          (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
            rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
              ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists
    have hg : softenedUnitApp M F Y ≫ softenedMap M F g = g ≫ softenedUnitApp M F Z ∧
        softenedMap M F g ≫ softenedRightApp M F Z = softenedRightApp M F Y ≫ M.map g :=
      Classical.choose_spec
        (F.uniqueLift (softenedUnitApp M F Y) (softenedRightApp M F Z)
          (unitFac M F Y).hi (unitFac M F Z).hp
          (g ≫ softenedUnitApp M F Z) (softenedRightApp M F Y ≫ M.map g) (by
            rw [← Category.assoc, (unitFac M F Y).fac, ← M.η.naturality g,
              ← (unitFac M F Z).fac, Category.assoc]; rfl)).exists
    have huniq := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Z)
      (unitFac M F X).hi (unitFac M F Z).hp
      ((f ≫ g) ≫ softenedUnitApp M F Z) (softenedRightApp M F X ≫ M.map (f ≫ g)) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality (f ≫ g),
          ← (unitFac M F Z).fac, Category.assoc]; rfl)
    have hfg : softenedUnitApp M F X ≫ softenedMap M F (f ≫ g) = (f ≫ g) ≫ softenedUnitApp M F Z ∧
        softenedMap M F (f ≫ g) ≫ softenedRightApp M F Z =
          softenedRightApp M F X ≫ M.map (f ≫ g) :=
      Classical.choose_spec huniq.exists
    have hcomp :
        softenedUnitApp M F X ≫ (softenedMap M F f ≫ softenedMap M F g) =
          (f ≫ g) ≫ softenedUnitApp M F Z ∧
        (softenedMap M F f ≫ softenedMap M F g) ≫ softenedRightApp M F Z =
          softenedRightApp M F X ≫ M.map (f ≫ g) := by
      constructor
      · rw [← Category.assoc, hf.1, Category.assoc, hg.1, ← Category.assoc]
      · rw [Category.assoc, hg.2, ← Category.assoc, hf.2, Category.assoc, M.map_comp]
    exact huniq.unique hfg hcomp

/-- The unit natural transformation l : 1_C ⟶ M^F. -/
noncomputable def softenedUnit {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) :
    𝟭 C ⟶ softenedFunctor M F where
  app := softenedUnitApp M F
  naturality {X Y} f := by
    have hf : softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
        softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
      Classical.choose_spec
        (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
          (unitFac M F X).hi (unitFac M F Y).hp
          (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
            rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
              ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists
    exact hf.1.symm

theorem main :
    ∀ (C : Type) [Category.{0} C] (M : CategoryTheory.Monad C)
      (F : OrthogonalFactorizationSystem C),
      IsIdempotentMonad M →
      ((∀ X : C, IsIso ((softenedUnit M F).app ((softenedFunctor M F).obj X))) ∨
       (∀ X : C, IsIso ((softenedFunctor M F).map ((softenedUnit M F).app X)))) →
      Nonempty (IdempotentMonadOn (softenedFunctor M F) (softenedUnit M F)) := by
  sorry

end OMA.S_mo_489579
