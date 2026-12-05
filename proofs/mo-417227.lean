import OMAStatements.S_mo_417227

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated
open DerivedCategory HomologicalComplex Opposite ZeroObject
open scoped CategoryTheory.Pretriangulated.Opposite

noncomputable section

universe u

private abbrev A := ModuleCat.{u} ℤ

local instance : HasDerivedCategory.{u + 1} A.{u} := HasDerivedCategory.standard A.{u}

private abbrev D := DerivedCategory A.{u}
private abbrev P : A.{u} := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev stalk (i : ℤ) : D.{u} := (singleFunctor A.{u} i).obj P.{u}

/-- An individual cycle can be represented by a map out of a stalk of the free module. -/
private lemma zero_homology_of_no_stalk_maps (K : CochainComplex A.{u} ℤ) (i : ℤ)
    (h : ∀ f : stalk.{u} i ⟶ Q.obj K, f = 0) : IsZero (K.homology i) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance x
  let c : P.{u} ⟶ K.cycles i :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ _ z).comp ULift.moduleEquiv.toLinearMap)
  let φ : (single A.{u} (.up ℤ) i).obj P.{u} ⟶ K :=
    mkHomFromSingle (c ≫ K.iCycles i) (by
      intro j hj
      subst j
      simp [Category.assoc])
  have hφ : Q.map φ = 0 := h _
  have hH : homologyMap φ i = 0 := by
    let e := homologyFunctorFactors A.{u} i
    have he := e.hom.naturality φ
    rw [Functor.comp_map, hφ, Functor.map_zero, zero_comp] at he
    change (HomologicalComplex.homologyFunctor A.{u} (.up ℤ) i).map φ = 0
    rw [← cancel_epi (e.hom.app _), comp_zero]
    exact he.symm
  have hc : cyclesMap φ i = (singleObjCyclesSelfIso (.up ℤ) i P.{u}).hom ≫ c := by
    rw [← cancel_mono (K.iCycles i), cyclesMap_i, Category.assoc,
      singleObjCyclesSelfIso_hom, Category.assoc]
    dsimp only [φ]
    rw [mkHomFromSingle_f]
  have hcz : c ≫ K.homologyπ i = 0 := by
    have he := homologyπ_naturality φ i
    rw [hH, comp_zero, hc, Category.assoc] at he
    apply (cancel_epi (singleObjCyclesSelfIso (.up ℤ) i P.{u}).hom).mp
    simpa only [comp_zero] using he.symm
  have hx := congrArg (fun f : P.{u} ⟶ K.homology i => f.hom (ULift.up 1)) hcz
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  have hc1 : c.hom (ULift.up 1) = z :=
    LinearMap.toSpanSingleton_apply_one ℤ (K.cycles i) z
  change (K.homologyπ i).hom z = x at hz
  rwa [hc1, hz] at hx

/-- All integer stalks of the free module jointly detect zero objects in the derived category. -/
private lemma isZero_of_no_stalk_maps (Y : D.{u})
    (h : ∀ (i : ℤ) (f : stalk.{u} i ⟶ Y), f = 0) : IsZero Y := by
  let K := Q.objPreimage Y
  let e := Q.objObjPreimageIso Y
  apply IsZero.of_iso (e := e.symm)
  have hz (i : ℤ) : IsZero ((homologyFunctor A.{u} i).obj (Q.obj K)) := by
    apply (zero_homology_of_no_stalk_maps K i ?_).of_iso
      ((homologyFunctorFactors A.{u} i).app K)
    intro f
    rw [← cancel_mono e.hom, zero_comp]
    exact h i _
  have hi : IsIso (0 : Q.obj K ⟶ (0 : D.{u})) := by
    apply (DerivedCategory.isIso_iff A.{u} _).mpr
    intro i
    exact (hz i).isIso ((homologyFunctor A.{u} i).map_isZero (isZero_zero D.{u})) _
  exact (isZero_zero D.{u}).of_iso (asIso (0 : Q.obj K ⟶ (0 : D.{u})))

/-- A morphism between differently placed free stalks is zero. -/
private lemma stalk_hom_eq_zero {i j : ℤ} (hij : i ≠ j) (f : stalk.{u} i ⟶ stalk.{u} j) :
    f = 0 := by
  let K := (CochainComplex.singleFunctor A.{u} i).obj P.{u}
  let L := (CochainComplex.singleFunctor A.{u} j).obj P.{u}
  have : K.IsKProjective := by
    have (n : ℤ) : Projective (K.X n) := by
      change Projective (((single A.{u} (.up ℤ) i).obj P.{u}).X n)
      infer_instance
    exact CochainComplex.isKProjective_of_projective K i
  let F := HomotopyCategory.quotient A.{u} (.up ℤ)
  let eK := (quotientCompQhIso A.{u}).app K
  let eL := (quotientCompQhIso A.{u}).app L
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (F.obj L)).surjective
    (eK.hom ≫ f ≫ eL.inv)
  obtain ⟨g, rfl⟩ := F.map_surjective g
  have hg0 : g = 0 := by
    apply from_single_hom_ext
    exact (isZero_single_obj_X (.up ℤ) j P.{u} i hij).eq_of_tgt _ _
  have hz : eK.hom ≫ f ≫ eL.inv = 0 := by simpa only [hg0, F.map_zero, Qh.map_zero] using hg.symm
  have hf : eK.hom ≫ f = 0 := by
    apply (cancel_mono eL.inv).mp
    exact (Category.assoc _ _ _).trans (hz.trans zero_comp.symm)
  exact (cancel_epi eK.hom).mp (hf.trans comp_zero.symm)

private lemma two_nsmul_stalk_hom_eq_zero {i j : ℤ}
    (f : stalk.{u} i ⟶ stalk.{u} j) (h : 2 • f = 0) : f = 0 := by
  by_cases hij : i = j
  · subst j
    let F := singleFunctor A.{u} i
    obtain ⟨g, rfl⟩ := F.map_surjective f
    have hg : 2 • g = 0 := F.map_injective (by simpa only [Functor.map_nsmul, Functor.map_zero] using h)
    have hg0 : g = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      rw [two_nsmul] at hg
      have hx := congrArg (fun a : P.{u} ⟶ P.{u} => (a.hom x).down) hg
      change (g.hom x).down + (g.hom x).down = 0 at hx
      change (g.hom x).down = 0
      omega
    rw [hg0, F.map_zero]
  · exact stalk_hom_eq_zero hij f

private lemma mulTwo_no_retraction (r : stalk.{u} 0 ⟶ stalk.{u} 0) :
    (2 • 𝟙 (stalk.{u} 0)) ≫ r ≠ 𝟙 (stalk.{u} 0) := by
  intro hr
  let F := singleFunctor A.{u} 0
  obtain ⟨s, rfl⟩ := F.map_surjective r
  have hs : 2 • s = 𝟙 P.{u} := by
    apply F.map_injective
    rw [F.map_nsmul, F.map_id]
    simpa only [nsmul_comp, Category.id_comp] using hr
  rw [two_nsmul] at hs
  have h := congrArg (fun a : P.{u} ⟶ P.{u} => (a.hom (ULift.up 1)).down) hs
  change (s.hom (ULift.up 1)).down + (s.hom (ULift.up 1)).down = 1 at h
  omega

private def oppositeStalkShift (i : ℤ) :
    (op (stalk.{u} 0) : Dᵒᵖ)⟦i⟧ ≅ op (stalk.{u} i) :=
  (shiftFunctorOpIso D.{u} i (-i) (by simp)).app _ ≪≫
    (((singleFunctors A.{u}).shiftIso (-i) i 0 (by simp)).app P.{u}).symm.op

private lemma oppositeStalkCogenerates (Y : Dᵒᵖ)
    (h : ∀ i : ℤ, Subsingleton (Y ⟶ (op (stalk.{u} 0) : Dᵒᵖ)⟦i⟧)) : IsZero Y := by
  apply IsZero.op
  apply isZero_of_no_stalk_maps
  intro i f
  apply Quiver.Hom.op_inj
  have hf := (h i).elim (f.op ≫ (oppositeStalkShift i).inv) 0
  simpa using congrArg (fun g => g ≫ (oppositeStalkShift i).hom) hf

/-- The third arrow in the triangle of multiplication by two is a nonzero ghost. -/
private lemma exists_ghost :
    ∃ (Z : D.{u}) (δ : Z ⟶ (stalk.{u} 0)⟦(1 : ℤ)⟧),
      δ ≠ 0 ∧ ∀ (i : ℤ) (g : stalk.{u} i ⟶ Z), g ≫ δ = 0 := by
  let m : stalk.{u} 0 ⟶ stalk.{u} 0 := 2 • 𝟙 _
  obtain ⟨Z, q, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle m
  let T := Triangle.mk m q δ
  change T ∈ distTriang D.{u} at hT
  refine ⟨Z, δ, ?_, ?_⟩
  · intro hδ
    have : Mono m := T.mono₁ hT hδ
    have : IsSplitMono m := isSplitMono_of_mono m
    exact mulTwo_no_retraction (retraction m) (IsSplitMono.id m)
  · intro i g
    let F := shiftFunctor D.{u} (1 : ℤ)
    have hm : F.map m = 2 • 𝟙 (F.obj (stalk.{u} 0)) :=
      (F.map_nsmul (f := 𝟙 (stalk.{u} 0)) (n := 2)).trans
        (congrArg (fun f => 2 • f) (F.map_id _))
    have hδ : δ ≫ (2 • 𝟙 ((stalk.{u} 0)⟦(1 : ℤ)⟧)) = 0 :=
      (congrArg (fun f => δ ≫ f) hm.symm).trans (comp_distTriang_mor_zero₃₁ T hT)
    have htwo : 2 • (g ≫ δ) = 0 := by
      simpa only [Category.assoc, comp_nsmul, Category.comp_id, comp_zero]
        using congrArg (fun h => g ≫ h) hδ
    let e := ((singleFunctors A.{u}).shiftIso 1 (-1) 0 (by decide)).app P.{u}
    have hz : (g ≫ δ) ≫ e.hom = 0 := by
      apply two_nsmul_stalk_hom_eq_zero
      rw [← nsmul_comp, htwo, zero_comp]
    exact (cancel_mono e.hom).mp (hz.trans (by simp))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417227.main) := by
  intro h
  obtain ⟨Z, δ, hn, hg⟩ := exists_ghost
  apply hn
  have ho := h Dᵒᵖ (op (stalk 0)) oppositeStalkCogenerates _ _ δ.op (by
    intro i g
    apply (cancel_mono (oppositeStalkShift i).hom).mp
    rw [Category.assoc, zero_comp]
    apply Quiver.Hom.unop_inj
    simpa only [unop_comp, Quiver.Hom.unop_op, unop_zero] using
      hg i (g ≫ (oppositeStalkShift i).hom).unop)
  simpa using congrArg Quiver.Hom.unop ho

end
