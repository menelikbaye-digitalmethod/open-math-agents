import OMAStatements.S_mo_69058
import Mathlib
open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_69058
private abbrev AG := AddCommGrpCat.{0}
private abbrev Zg := AddCommGrpCat.of ℤ
private def R (X : AG) := ∀ f : X ⟶ Zg, f = 0
private lemma inj_mem (D : AG) [Injective D] : R D := by
 intro f
 apply AddCommGrpCat.ext
 intro x
 change f.hom x = 0
 let a : ℤ := f.hom x
 let n : ℤ := a.natAbs + 1
 have hn : 0 < n := by dsimp [n]; omega
 let m : Zg ⟶ Zg := AddCommGrpCat.ofHom (zmultiplesHom ℤ n)
 have : Mono m := (AddCommGrpCat.mono_iff_injective _).2 (by intro i j e; change i * n = j * n at e; exact mul_right_cancel₀ (ne_of_gt hn) e)
 let g : Zg ⟶ D := AddCommGrpCat.ofHom (zmultiplesHom D x)
 let t := Injective.factorThru g m
 have h := congrArg (fun (l : Zg ⟶ D) => l.hom 1) (Injective.comp_factorThru g m)
 change t.hom ((1 : ℤ) • n) = (1 : ℤ) • x at h
 simp only [one_zsmul] at h
 have hd : n ∣ a := by
  refine ⟨f.hom (t.hom 1), ?_⟩
  change f.hom x = _
  rw [← h]
  calc
   _ = f.hom (t.hom (n • (1 : ℤ))) := by simp
   _ = _ := by rw [map_zsmul, map_zsmul, zsmul_eq_mul]; simp
 have hn' : n.natAbs = a.natAbs + 1 := by omega
 have hh := Int.natAbs_dvd_natAbs.mpr hd
 by_contra ha
 change a ≠ 0 at ha
 have := Nat.le_of_dvd (show 0 < a.natAbs by omega) hh
 omega
private lemma adapted : Adapted (𝟭 AG) R := by
  refine ⟨?_, ?_, ?_⟩
  · intro J D c hc h f
    apply hc.hom_ext
    intro j
    rw [h j (c.ι.app j ≫ f), comp_zero]
  · intro K _ h
    exact h
  · intro X
    exact ⟨Injective.under X, inj_mem _, Injective.ι X, inferInstance⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69058.main) := by
  intro hyp
  obtain ⟨m, hw, hr⟩ := hyp AG AG (𝟭 AG) R adapted
  let c := ComplexShape.up ℤ
  let S : Plus AG := ⟨(HomologicalComplex.single AG c 0).obj Zg, 0, fun i hi => HomologicalComplex.isZero_single_obj_X c 0 Zg i (ne_of_lt hi)⟩
  let d := (cofibrations (Plus AG)).factorizationData (trivialFibrations _) (initial.to S)
  have hQ : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2 ((cofibration_iff _).2 d.hi)
  have hq := (hw _ _ d.p).1 ((weakEquivalence_iff _).2 d.hp.2)
  have hz : d.p.hom = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst i
      let e := HomologicalComplex.singleObjXSelf c 0 Zg
      apply (cancel_mono e.hom).1
      rw [hr d.Z hQ 0 (d.p.hom.f 0 ≫ e.hom), HomologicalComplex.zero_f_apply, zero_comp]
    · exact (HomologicalComplex.isZero_single_obj_X c 0 Zg i hi).eq_of_tgt _ _
  have he := (quasiIsoAt_iff_isIso_homologyMap d.p.hom 0).1 ((quasiIso_iff _).1 hq 0)
  rw [hz, HomologicalComplex.homologyMap_zero] at he
  let e := HomologicalComplex.singleObjHomologySelfIso c 0 Zg
  let f : d.Z.obj.homology 0 ⟶ Zg := (0 : d.Z.obj.homology 0 ⟶ S.obj.homology 0) ≫ e.hom
  have hf : Epi f := by dsimp [f]; infer_instance
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective f).1 hf (1 : ℤ)
  simp [f] at hx
