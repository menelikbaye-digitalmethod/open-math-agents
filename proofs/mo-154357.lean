import OMAStatements.S_mo_154357
import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_154357
theorem OMA.solution : type_of% @OMA.S_mo_154357.main := by
  constructor
  · intro X Y f y S A _ _ _ _ _ _ _ _
    dsimp only
    let k := (Y.residueField y : Type)
    let p := pullback.snd f (Y.fromSpecResidueField y)
    haveI : IsSepClosed S := IsSepClosure.sep_closed (k := k)
    haveI : Algebra.IsAlgebraic k A := IsAlgClosure.isAlgebraic
    haveI : Algebra.IsAlgebraic S A := Algebra.IsAlgebraic.tower_top (K := k) S
    constructor
    · exact Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
    · have h : sp S A ≫ sp k S = sp k A := by
        unfold sp
        rw [← Spec.map_comp]
        congr 1
        ext x
        exact (IsScalarTower.algebraMap_apply k S A x).symm
      exact ⟨(pullbackLeftPullbackSndIso p (sp k S) (sp S A)) ≪≫ pullback.congrHom rfl h⟩
  · intro S A _ _ _ _ _ hn ⟨e⟩
    apply hn
    let i := (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ Scheme.ΓSpecIso (CommRingCat.of S)
    let r : A ≃+* S := i.commRingCatIsoToRingEquiv
    haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed S
    exact IsAlgClosed.of_ringEquiv A S r
