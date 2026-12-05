import OMAStatements.S_mo_259261
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_259261

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}
variable {L : C ⥤ C} (adj : L ⊣ (T : C ⥤ C))

private def secondMap (A : Monad.Algebra T) : L.obj (T.obj A.A) ⟶ L.obj A.A :=
  (adj.homEquiv (T.obj A.A) (L.obj A.A)).symm
    (T.map (adj.unit.app A.A) ≫ T.μ.app (L.obj A.A))

private theorem transpose_secondMap (A : Monad.Algebra T) {X : C} (g : L.obj A.A ⟶ X) :
    adj.homEquiv (T.obj A.A) X (secondMap adj A ≫ g) =
      T.map (adj.homEquiv A.A X g) ≫ T.μ.app X := by
  rw [secondMap, adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  change ((T : C ⥤ C).map (adj.unit.app A.A) ≫ T.μ.app (L.obj A.A)) ≫
      (T : C ⥤ C).map g = (T : C ⥤ C).map (adj.unit.app A.A ≫ (T : C ⥤ C).map g) ≫
      T.μ.app X
  rw [Category.assoc, ← T.μ.naturality g]
  change T.map (adj.unit.app A.A) ≫ T.map (T.map g) ≫ T.μ.app X = _
  rw [Functor.map_comp, Category.assoc]

private theorem coequalizes_iff (A : Monad.Algebra T) {X : C} (g : L.obj A.A ⟶ X) :
    L.map A.a ≫ g = secondMap adj A ≫ g ↔
      T.map (adj.homEquiv A.A X g) ≫ T.μ.app X = A.a ≫ adj.homEquiv A.A X g := by
  rw [← (adj.homEquiv (T.obj A.A) X).apply_eq_iff_eq,
    adj.homEquiv_naturality_left, transpose_secondMap]
  exact eq_comm

variable [HasCoequalizers C]

private noncomputable abbrev coequalizerObj (A : Monad.Algebra T) : C :=
  coequalizer (L.map A.a) (secondMap adj A)

private def underlying {A : Monad.Algebra T} {X : C} (f : A ⟶ T.free.obj X) :
    A.A ⟶ T.obj X := f.f

private noncomputable def descendAlgebraHom (A : Monad.Algebra T) (X : C)
    (f : A ⟶ T.free.obj X) : coequalizerObj adj A ⟶ X :=
  coequalizer.desc ((adj.homEquiv A.A X).symm (underlying f))
    ((coequalizes_iff adj A _).mpr (by
      rw [(adj.homEquiv A.A X).apply_symm_apply]
      exact f.h))

private noncomputable def algebraHomEquiv (A : Monad.Algebra T) (X : C) :
    (coequalizerObj adj A ⟶ X) ≃ (A ⟶ T.free.obj X) where
  toFun g :=
    { f := adj.homEquiv A.A X (coequalizer.π (L.map A.a) (secondMap adj A) ≫ g)
      h := (coequalizes_iff adj A _).mp (coequalizer.condition_assoc _ _ _) }
  invFun := descendAlgebraHom adj A X
  left_inv g := by
    apply coequalizer.hom_ext (f := L.map A.a) (g := secondMap adj A)
    rw [descendAlgebraHom, coequalizer.π_desc]
    exact (adj.homEquiv A.A X).symm_apply_apply _
  right_inv f := by
    apply Monad.Algebra.Hom.ext
    change adj.homEquiv A.A X (coequalizer.π (L.map A.a) (secondMap adj A) ≫
      descendAlgebraHom adj A X f) = underlying f
    rw [descendAlgebraHom, coequalizer.π_desc]
    exact (adj.homEquiv A.A X).apply_symm_apply (underlying f)

private theorem algebraHomEquiv_natural (A : Monad.Algebra T) (X Y : C)
    (g : X ⟶ Y) (f : coequalizerObj adj A ⟶ X) :
    algebraHomEquiv adj A Y (f ≫ g) = algebraHomEquiv adj A X f ≫ T.free.map g := by
  apply Monad.Algebra.Hom.ext
  change adj.homEquiv A.A Y (coequalizer.π (L.map A.a) (secondMap adj A) ≫ (f ≫ g)) =
    adj.homEquiv A.A X (coequalizer.π (L.map A.a) (secondMap adj A) ≫ f) ≫ (T : C ⥤ C).map g
  exact (congrArg (adj.homEquiv A.A Y) (Category.assoc _ _ _).symm).trans
    (adj.homEquiv_naturality_right _ _)

theorem free_isRightAdjoint (adj : L ⊣ (T : C ⥤ C)) : T.free.IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (algebraHomEquiv adj) (algebraHomEquiv_natural adj)).isRightAdjoint

end OMA.P_mo_259261

theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C category T
  constructor
  · intro h
    letI : T.free.IsRightAdjoint := h
    exact (show (T.free ⋙ T.forget).IsRightAdjoint from inferInstance)
  · intro hCoequalizers h
    letI : HasCoequalizers C := hCoequalizers
    letI : (T : C ⥤ C).IsRightAdjoint := h
    exact OMA.P_mo_259261.free_isRightAdjoint (T := T)
      (Adjunction.ofIsRightAdjoint (T : C ⥤ C))
