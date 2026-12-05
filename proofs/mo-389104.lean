import OMAStatements.S_mo_389104
import Mathlib

namespace OMA.P_mo_389104

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ExactPairing CategoryTheory.Abelian
open CategoryTheory.Category

universe v u d w

section DerivedAdjunction

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev cochainShape := ComplexShape.up ℤ

private def cochainAdjunction {G F : C ⥤ C} [G.Additive] [F.Additive] (a : G ⊣ F) :
    G.mapHomologicalComplex cochainShape ⊣ F.mapHomologicalComplex cochainShape :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app K :=
            { f := fun n => a.unit.app (K.X n)
              comm' := fun i j _ => (a.unit.naturality (K.d i j)).symm }
          naturality := by
            intro K L f
            ext n
            exact a.unit.naturality (f.f n) }
      counit :=
        { app K :=
            { f := fun n => a.counit.app (K.X n)
              comm' := fun i j _ => (a.counit.naturality (K.d i j)).symm }
          naturality := by
            intro K L f
            ext n
            exact a.counit.naturality (f.f n) }
      left_triangle := by
        ext K n
        change G.map (a.unit.app (K.X n)) ≫ 𝟙 _ ≫ a.counit.app (G.obj (K.X n)) = 𝟙 _
        simpa only [id_comp, Functor.id_obj] using a.left_triangle_components (K.X n)
      right_triangle := by
        ext K n
        change a.unit.app (F.obj (K.X n)) ≫ 𝟙 _ ≫ F.map (a.counit.app (K.X n)) = 𝟙 _
        simpa only [id_comp, Functor.id_obj] using a.right_triangle_components (K.X n) }

variable {G F : C ⥤ C} [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (a : G ⊣ F)

private lemma cochainUnit_single (A : C) :
    ((cochainAdjunction a).unit.app ((CochainComplex.singleFunctor C 0).obj A)) ≫
      (F.mapHomologicalComplex cochainShape).map
        ((G.mapCochainComplexSingleFunctor 0).hom.app A) ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app (G.obj A) =
    (CochainComplex.singleFunctor C 0).map (a.unit.app A) := by
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [HomologicalComplex.comp_f]
    change a.unit.app _ ≫ F.map
        (((G.mapCochainComplexSingleFunctor 0).hom.app A).f 0) ≫
        ((F.mapCochainComplexSingleFunctor 0).hom.app (G.obj A)).f 0 = _
    simp only [Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
      CochainComplex.singleFunctors, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, Functor.map_comp, assoc]
    rw [← F.map_comp_assoc (HomologicalComplex.singleObjXSelf cochainShape 0 (G.obj A)).inv,
      Iso.inv_hom_id, F.map_id, id_comp]
    exact a.unit.naturality_assoc (HomologicalComplex.singleObjXSelf cochainShape 0 A).hom _
      |>.symm
  · apply (HomologicalComplex.isZero_single_obj_X cochainShape 0 A k hk).eq_of_src

variable [HasDerivedCategory.{d} C]

private noncomputable def derivedAdjunction : G.mapDerivedCategory ⊣ F.mapDerivedCategory := by
  letI : CatCommSq (G.mapHomologicalComplex cochainShape) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (F.mapHomologicalComplex cochainShape) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  exact (cochainAdjunction a).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso C cochainShape) DerivedCategory.Q
    (HomologicalComplex.quasiIso C cochainShape) G.mapDerivedCategory F.mapDerivedCategory

private lemma derivedUnit_single (A : C) :
    (derivedAdjunction a).unit.app ((DerivedCategory.singleFunctor C 0).obj A) ≫
      F.mapDerivedCategory.map ((G.mapDerivedCategorySingleFunctor 0).hom.app A) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj A) =
    (DerivedCategory.singleFunctor C 0).map (a.unit.app A) := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  letI : CatCommSq (G.mapHomologicalComplex cochainShape) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (F.mapHomologicalComplex cochainShape) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  change ((cochainAdjunction a).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso C cochainShape) DerivedCategory.Q
    (HomologicalComplex.quasiIso C cochainShape) G.mapDerivedCategory F.mapDerivedCategory).unit.app
    (DerivedCategory.Q.obj K) ≫ _ ≫ _ = _
  rw [Adjunction.localization_unit_app]
  simp only [assoc]
  change DerivedCategory.Q.map ((cochainAdjunction a).unit.app K) ≫
      F.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex cochainShape).obj K) ≫
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app K) ≫
      F.mapDerivedCategory.map ((G.mapDerivedCategorySingleFunctor 0).hom.app A) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj A) = _
  let t := (G.mapCochainComplexSingleFunctor 0).hom.app A
  have hG : G.mapDerivedCategoryFactors.inv.app K ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app A = DerivedCategory.Q.map t :=
    G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app A
  have hF : F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj (G.obj A)) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj A) =
    DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app (G.obj A)) :=
    F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app (G.obj A)
  have hnat := F.mapDerivedCategoryFactors.inv.naturality t
  change DerivedCategory.Q.map ((F.mapHomologicalComplex cochainShape).map t) ≫
      F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C 0).obj (G.obj A)) =
    F.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex cochainShape).obj K) ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map t) at hnat
  erw [← F.mapDerivedCategory.map_comp_assoc, hG, ← reassoc_of% hnat, hF,
    ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  exact congrArg DerivedCategory.Q.map (cochainUnit_single a A)

variable [HasExt.{w} C]

private lemma extMap_bijective (A B X : C) (e : G.obj A ≅ B) :
    Function.Bijective (fun α : Ext.{w} B X 1 =>
      (Ext.mk₀ (a.unit.app A ≫ F.map e.hom)).comp (α.mapExactFunctor F) (zero_add 1)) := by
  let S := DerivedCategory.singleFunctor C 0
  let left := (G.mapDerivedCategorySingleFunctor 0).app A ≪≫ S.mapIso e
  let right := (F.mapDerivedCategory.commShiftIso (1 : ℤ)).app (S.obj X) ≪≫
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).mapIso
      ((F.mapDerivedCategorySingleFunctor 0).app X)
  let b₀ := Ext.homEquiv (X := B) (Y := X) (n := 1)
  let b₁ := left.symm.homCongr (Iso.refl ((S.obj X)⟦(1 : ℤ)⟧))
  let b₂ := (derivedAdjunction a).homEquiv (S.obj A) ((S.obj X)⟦(1 : ℤ)⟧)
  let b₃ := (Iso.refl (S.obj A)).homCongr right
  let b₄ := (Ext.homEquiv (X := A) (Y := F.obj X) (n := 1)).symm
  let b := (((b₀.trans b₁).trans b₂).trans b₃).trans b₄
  have hu :
      S.map (a.unit.app A ≫ F.map e.hom) ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app B =
      (derivedAdjunction a).unit.app (S.obj A) ≫ F.mapDerivedCategory.map left.hom := by
    have hnat := (F.mapDerivedCategorySingleFunctor 0).inv.naturality e.hom
    change S.map (F.map e.hom) ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app B =
      (F.mapDerivedCategorySingleFunctor 0).inv.app (G.obj A) ≫
        F.mapDerivedCategory.map (S.map e.hom) at hnat
    have hunit := derivedUnit_single a A
    change _ = S.map (a.unit.app A) at hunit
    rw [S.map_comp, assoc, hnat, ← hunit]
    simp [left, Functor.map_comp, assoc, S]
  suffices hfun : (⇑b : Ext.{w} B X 1 → Ext.{w} A (F.obj X) 1) =
      (fun α => (Ext.mk₀ (a.unit.app A ≫ F.map e.hom)).comp
        (α.mapExactFunctor F) (zero_add 1)) by
    rw [← hfun]
    exact b.bijective
  funext α
  apply (Ext.homEquiv (X := A) (Y := F.obj X) (n := 1)).injective
  simp only [b, Equiv.trans_apply, b₄, Equiv.apply_symm_apply,
    Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    Ext.mapExactFunctor_hom, ShiftedHom.map, assoc]
  rw [reassoc_of% hu]
  simp [b₀, b₁, b₂, b₃, right, Adjunction.homEquiv_unit, Functor.map_comp, assoc, S]

end DerivedAdjunction

section PullbackExtension

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

private lemma pullbackExtension (S : ShortComplex C) (h : S.ShortExact) {A : C}
    (c : A ⟶ S.X₃) :
    ∃ (j : S.X₁ ⟶ pullback S.g c) (w' : j ≫ pullback.snd S.g c = 0)
      (h' : (ShortComplex.mk j (pullback.snd S.g c) w').ShortExact),
      j ≫ pullback.fst S.g c = S.f ∧
        h'.extClass = (Ext.mk₀ c).comp h.extClass (zero_add 1) := by
  let j : S.X₁ ⟶ pullback S.g c := pullback.lift S.f 0 (by simp)
  have hj : j ≫ pullback.fst S.g c = S.f := pullback.lift_fst _ _ _
  have w' : j ≫ pullback.snd S.g c = 0 := pullback.lift_snd _ _ _
  let P := ShortComplex.mk j (pullback.snd S.g c) w'
  have := h.mono_f
  have := h.epi_g
  have : Mono j := mono_of_mono_fac hj
  have hk : IsLimit (KernelFork.ofι P.f P.zero) := by
    refine KernelFork.IsLimit.ofι' j w' ?_
    intro B k hk
    have hz : (k ≫ pullback.fst S.g c) ≫ S.g = 0 := by
      rw [assoc, pullback.condition, ← assoc, hk, zero_comp]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' h.exact.fIsKernel _ hz
    refine ⟨l, pullback.hom_ext ?_ ?_⟩
    · simpa only [KernelFork.ι_ofι, assoc, hj] using hl
    · simp only [assoc, w', comp_zero, hk]
  have h' : P.ShortExact :=
    .mk' (P.exact_of_f_is_kernel hk) (inferInstanceAs (Mono j))
      (Abelian.epi_pullback_of_epi_f S.g c)
  let m : P ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := pullback.fst S.g c
      τ₃ := c
      comm₁₂ := by simpa [P] using hj.symm
      comm₂₃ := by simpa [P] using (pullback.condition (f := S.g) (g := c)) }
  refine ⟨j, w', h', hj, ?_⟩
  simpa [m] using h'.extClass_naturality h m

end PullbackExtension

end OMA.P_mo_389104

open OMA.P_mo_389104
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ExactPairing CategoryTheory.Abelian
open CategoryTheory.Category

theorem OMA.solution : type_of% @OMA.S_mo_389104.main := by
  intro C _ _ _ _ X Y
  dsimp only
  have := HasExt.standard C
  have := HasDerivedCategory.standard C
  let G := tensorRight Y
  let F := tensorRight Yᘁ
  let a : G ⊣ F := tensorRightAdjunction Y Yᘁ
  have : G.IsLeftAdjoint := a.isLeftAdjoint
  have : F.IsRightAdjoint := a.isRightAdjoint
  have : G.IsRightAdjoint := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
  have : F.IsLeftAdjoint := (tensorRightAdjunction Yᘁ (Yᘁ)ᘁ).isLeftAdjoint
  have : G.Additive := G.additive_of_preserves_binary_products
  have : F.Additive := F.additive_of_preserves_binary_products
  let c := coevaluation Y Yᘁ
  have hc : a.unit.app (𝟙_ C) ≫ F.map (λ_ Y).hom = c := by
    rw [← a.homEquiv_unit (𝟙_ C) Y (λ_ Y).hom]
    change (tensorRightAdjunction Y Yᘁ).homEquiv (𝟙_ C) Y (λ_ Y).hom = c
    simp only [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    dsimp [tensorRightHomEquiv, c]
    monoidal
  let n₀ := ((Ext.mk₀ c).precomp (F.obj X) (zero_add 1)).comp (F.mapExtAddHom Y X 1)
  have hn : Function.Bijective n₀ := by
    change Function.Bijective (fun α : Ext Y X 1 =>
      (Ext.mk₀ c).comp (α.mapExactFunctor F) (zero_add 1))
    simpa only [hc] using extMap_bijective a (𝟙_ C) Y X (λ_ Y)
  let n := AddEquiv.ofBijective n₀ hn
  refine ⟨n, ?_⟩
  intro E i p w h
  let S := ShortComplex.mk i p w
  obtain ⟨j, w', h', hj, hExt⟩ := pullbackExtension (S.map F) (h.map_of_exact F) c
  refine ⟨j, w', h', hj, ?_⟩
  change (Ext.mk₀ c).comp (h.extClass.mapExactFunctor F) (zero_add 1) = h'.extClass
  exact (congrArg (fun α => (Ext.mk₀ c).comp α (zero_add 1))
    (Ext.mapExactFunctor_extClass F h)).trans hExt.symm
