import OMAStatements.S_mo_299629
import Mathlib

namespace Aux299629

open CategoryTheory Limits HomologicalComplex

abbrev R4 : Type := ZMod 4

lemma two_two (x : R4) : 2 * (2 * x) = 0 := by revert x; decide

lemma two_div (x : R4) (h : 2 * x = 0) : ∃ k : R4, x = 2 * k := by revert x; decide

def dl (i j : ℤ) : (PLift (0 ≤ i) → R4) →ₗ[R4] (PLift (0 ≤ j) → R4) where
  toFun v := fun _ => if h : 0 ≤ i then 2 * v ⟨h⟩ else 0
  map_add' := by
    intro v w; funext _; split_ifs <;> simp [mul_add]
  map_smul' := by
    intro c v; funext _; split_ifs <;> simp [mul_left_comm]

lemma dl_apply (i j : ℤ) (v : PLift (0 ≤ i) → R4) (q : PLift (0 ≤ j)) :
    dl i j v q = if h : 0 ≤ i then 2 * v ⟨h⟩ else 0 := rfl

noncomputable def F : CochainComplex (ModuleCat.{0} R4) ℤ where
  X n := ModuleCat.of R4 (PLift (0 ≤ n) → R4)
  d i j := if i + 1 = j then ModuleCat.ofHom (dl i j) else 0
  shape i j h := by
    have h' : ¬ (i + 1 = j) := h
    simp [h']
  d_comp_d' i j k hij hjk := by
    have h1 : i + 1 = j := hij
    have h2 : j + 1 = k := hjk
    simp only [h1, h2, if_true]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext q
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, dl_apply]
    split_ifs <;> simp [two_two] <;> rfl

lemma F_d (i : ℤ) : F.d i (i+1) = ModuleCat.ofHom (dl i (i+1)) := by
  simp [F]

abbrev Mk : Submodule R4 (PLift ((0:ℤ) ≤ 0) → R4) := LinearMap.ker (dl 0 1)

noncomputable abbrev M : ModuleCat.{0} R4 := ModuleCat.of R4 Mk

noncomputable def φ : M ⟶ F.X 0 := ModuleCat.ofHom Mk.subtype

lemma φ_d : φ ≫ F.d 0 1 = 0 := by
  have h : F.d 0 1 = ModuleCat.ofHom (dl 0 1) := F_d 0
  rw [h]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact LinearMap.mem_ker.mp m.2

noncomputable def ι : (single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M ⟶ F :=
  mkHomFromSingle φ (by
    intro k hk
    have : (0:ℤ) + 1 = k := hk
    subst this
    exact φ_d)

lemma F_exact (n : ℤ) (hn : n ≠ 0) : F.ExactAt n := by
  rw [exactAt_iff' F (n-1) n (n+1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hg : (F.sc' (n-1) n (n+1)).g = ModuleCat.ofHom (dl n (n+1)) := F_d n
  have hf : (F.sc' (n-1) n (n+1)).f = ModuleCat.ofHom (dl (n-1) n) := by
    show F.d (n-1) n = _
    simp [F]
  rw [hg] at hx
  obtain ⟨x', hx'⟩ : ∃ x' : PLift (0 ≤ n) → R4, x' = x := ⟨x, rfl⟩
  by_cases h : 0 ≤ n
  · have h2 : dl n (n+1) x' ⟨by omega⟩ = 0 := by
      rw [hx']
      exact congrFun hx _
    have h3 : 2 * x' ⟨h⟩ = 0 := by
      rw [dl_apply, dif_pos h] at h2
      exact h2
    obtain ⟨k, hk⟩ := two_div _ h3
    refine ⟨(fun _ => k : PLift (0 ≤ n-1) → R4), ?_⟩
    rw [hf]
    funext q
    rw [← hx']
    show dl (n-1) n (fun _ => k) q = x' q
    rw [dl_apply, dif_pos (by omega)]
    exact hk.symm
  · refine ⟨0, ?_⟩
    funext q
    exact absurd q.down h

lemma ι_qi0 : QuasiIsoAt ι 0 := by
  rw [quasiIsoAt_iff' ι (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros]
  · have e : ι.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ φ := mkHomFromSingle_f _ _
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx' : (ConcreteCategory.hom (F.d 0 1)) x = 0 := hx
      have hd : F.d 0 1 = ModuleCat.ofHom (dl 0 1) := F_d 0
      rw [hd] at hx'
      refine ⟨(singleObjXSelf (ComplexShape.up ℤ) 0 M).inv (⟨x, LinearMap.mem_ker.mpr hx'⟩ : Mk), ?_⟩
      show (ConcreteCategory.hom (ι.f 0)) _ = x
      rw [e, ConcreteCategory.comp_apply]
      have key : (ConcreteCategory.hom (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom)
          ((ConcreteCategory.hom (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv)
            (⟨x, LinearMap.mem_ker.mpr hx'⟩ : Mk)) = (⟨x, LinearMap.mem_ker.mpr hx'⟩ : Mk) := by
        simp
      rw [key]
      rfl
    · show Mono (ι.f 0)
      rw [e]
      have : Mono φ := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      infer_instance
  · show ((single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M).d (-1) 0 = 0
    simp
  · show ((single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M).d 0 1 = 0
    simp
  · show F.d (-1) 0 = 0
    have hd : F.d (-1) 0 = ModuleCat.ofHom (dl (-1) 0) := F_d (-1)
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext q
    show dl (-1) 0 v q = 0
    rw [dl_apply, dif_neg (by omega)]

instance ι_qi : QuasiIso ι := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = 0
  · subst hn; exact ι_qi0
  · rw [quasiIsoAt_iff_exactAt ι n (exactAt_single_obj _ _ _ _ hn)]
    exact F_exact n hn

lemma M_two (m : M) : (2 : R4) • m = 0 := by
  apply Subtype.ext
  funext q
  have h := m.2
  have h2 := congrFun (LinearMap.mem_ker.mp h) ⟨zero_le_one⟩
  rw [dl_apply] at h2
  simp only [le_refl, dite_true] at h2
  have : q = ⟨le_refl 0⟩ := rfl
  subst this
  simpa using h2

lemma no_qi (f : F ⟶ (single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M)
    (hf : QuasiIso f) : False := by
  have hq : φ ≫ (f.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    obtain ⟨k, hk⟩ := two_div (m.1 ⟨le_refl 0⟩) (by
      have h2 := congrFun (LinearMap.mem_ker.mp m.2) ⟨zero_le_one⟩
      rw [dl_apply] at h2
      simpa using h2)
    have hm : (ModuleCat.Hom.hom φ) m = (2 : R4) • (show F.X 0 from fun _ => k) := by
      funext q
      exact hk
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hm, map_smul, map_smul, M_two]
    rfl
  have hq2 : φ ≫ f.f 0 = 0 := by
    rw [← cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom]
    simpa using hq
  have h0 : ι ≫ f = 0 := by
    apply from_single_hom_ext
    simp [ι, hq2]
  have hqi : QuasiIso (ι ≫ f) := inferInstance
  rw [h0] at hqi
  have hI : IsIso (homologyMap (0 : (single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M ⟶ _) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).mp (hqi.quasiIsoAt 0)
  rw [homologyMap_zero] at hI
  have hz : IsZero (((single (ModuleCat.{0} R4) (ComplexShape.up ℤ) 0).obj M).homology 0) := by
    rw [IsZero.iff_id_eq_zero]
    have h1 := @IsIso.hom_inv_id _ _ _ _ _ hI
    rw [zero_comp] at h1
    exact h1.symm
  have hzM : IsZero M := IsZero.of_iso hz (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).symm
  have hs := ModuleCat.subsingleton_of_isZero hzM
  have hmem : (fun _ => (2 : R4)) ∈ Mk := by
    rw [LinearMap.mem_ker]
    funext q
    rw [dl_apply, dif_pos (le_refl 0)]
    exact two_two 1
  have h5 := congrArg Subtype.val (hs.elim (⟨_, hmem⟩ : Mk) 0)
  have h6 : (2 : R4) = 0 := congrFun h5 ⟨le_refl 0⟩
  exact absurd h6 (by decide)

end Aux299629

theorem OMA.solution : type_of% @OMA.S_mo_299629.main := by
  intro H
  have h := H Aux299629.R4 Aux299629.M Aux299629.F
    (fun n => by
      show Module.Free Aux299629.R4 (PLift (0 ≤ n) → Aux299629.R4)
      infer_instance)
    (by
      let _ := HasDerivedCategory.standard (ModuleCat.{0} Aux299629.R4)
      exact ⟨(CategoryTheory.asIso (DerivedCategory.Q.map Aux299629.ι)).symm⟩)
  obtain ⟨f, hf⟩ := h
  exact Aux299629.no_qi f hf
