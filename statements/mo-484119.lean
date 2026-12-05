import Mathlib

/-!
# Preservation of reflexive coequalizers by a lax monad morphism

Source: https://mathoverflow.net/questions/484119
Credit: @harryxo

The question asks for sufficient conditions under which a lax monad morphism induces a
functor between Eilenberg–Moore categories preserving reflexive coequalizers.

Formalization notes:
* The base categories are locally presentable and the monads are accessible, as in the question.
* A lax morphism over `F : C ⥤ D` has a natural transformation from `F ⋙ T` to `S ⋙ F`,
  with the unit and multiplication equations. Its algebra functor sends a structure map
  `a : S.obj X ⟶ X` to the component of the transformation followed by `F.map a`.
* Mathlib represents reflexive coequalizers as colimits of shape `WalkingReflexivePair`.
* The sufficient conditions in `main` are that the underlying functors of both monads and
  the base functor preserve reflexive coequalizers. The component maps of the transformation
  may be arbitrary subject to the two lax morphism equations.
-/

namespace OMA.S_mo_484119

open CategoryTheory Category Limits

universe u₁ u₂ v₁ v₂ w

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The structure transformation of a lax monad morphism over a fixed functor. -/
structure LaxMonadMorphism (S : Monad C) (T : Monad D) (F : C ⥤ D) where
  hom : F ⋙ (T : D ⥤ D) ⟶ (S : C ⥤ C) ⋙ F
  unit (X : C) : T.η.app (F.obj X) ≫ hom.app X = F.map (S.η.app X)
  mul (X : C) : T.μ.app (F.obj X) ≫ hom.app X =
    T.map (hom.app X) ≫ hom.app (S.obj X) ≫ F.map (S.μ.app X)

/-- Apply a lax monad morphism to the structure map of an algebra. -/
def LaxMonadMorphism.algebraFunctor {S : Monad C} {T : Monad D} {F : C ⥤ D}
    (m : LaxMonadMorphism S T F) : S.Algebra ⥤ T.Algebra where
  obj A :=
    { A := F.obj A.A
      a := m.hom.app A.A ≫ F.map A.a
      unit := by
        rw [← assoc, m.unit, ← F.map_comp, A.unit]
        exact F.map_id A.A
      assoc := by
        change T.μ.app (F.obj A.A) ≫ (m.hom.app A.A ≫ F.map A.a) =
          T.map (m.hom.app A.A ≫ F.map A.a) ≫ (m.hom.app A.A ≫ F.map A.a)
        have h : T.map (F.map A.a) ≫ m.hom.app A.A =
            m.hom.app (S.obj A.A) ≫ F.map (S.map A.a) :=
          m.hom.naturality A.a
        rw [← assoc, m.mul, assoc, assoc, ← F.map_comp, A.assoc, F.map_comp,
          Functor.map_comp, assoc, ← assoc (m.hom.app (S.obj A.A)), ← h, assoc] }
  map {A B} f :=
    { f := F.map f.f
      h := by
        change T.map (F.map f.f) ≫ (m.hom.app B.A ≫ F.map B.a) =
          (m.hom.app A.A ≫ F.map A.a) ≫ F.map f.f
        have h : T.map (F.map f.f) ≫ m.hom.app B.A =
            m.hom.app A.A ≫ F.map (S.map f.f) :=
          m.hom.naturality f.f
        rw [← assoc, h, assoc, ← F.map_comp, f.h, F.map_comp, assoc] }
  map_id A := Monad.Algebra.Hom.ext (F.map_id A.A)
  map_comp f g := Monad.Algebra.Hom.ext (F.map_comp f.f g.f)

theorem main : ∀ [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (S : Monad C) (T : Monad D)
    [Functor.IsAccessible.{w} (S : C ⥤ C)] [Functor.IsAccessible.{w} (T : D ⥤ D)]
    (F : C ⥤ D) (m : LaxMonadMorphism S T F)
    [PreservesColimitsOfShape WalkingReflexivePair (S : C ⥤ C)]
    [PreservesColimitsOfShape WalkingReflexivePair (T : D ⥤ D)]
    [PreservesColimitsOfShape WalkingReflexivePair F],
    PreservesColimitsOfShape WalkingReflexivePair m.algebraFunctor := by
  sorry

end OMA.S_mo_484119
