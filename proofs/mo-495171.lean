import OMAStatements.S_mo_495171

namespace MO495171

open OMA.S_mo_495171 CategoryTheory

private lemma hom_ext {E₁ E₂ : VBun} {φ ψ : E₁ ⟶ E₂} (hbase : φ.base = ψ.base)
    (htot : ∀ p, VBun.Hom.toTotalSpace φ p = VBun.Hom.toTotalSpace ψ p) : φ = ψ := by
  rcases φ with ⟨b₁, f₁, c₁⟩
  rcases ψ with ⟨b₂, f₂, c₂⟩
  dsimp at hbase
  subst hbase
  congr 1
  funext x
  ext v
  have hv := htot ⟨x, v⟩
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hv).2

private noncomputable def transportFiber {B : Type} {F : B → Type}
    [∀ b, AddCommGroup (F b)] [∀ b, Module ℝ (F b)]
    {b₁ b₂ : B} (h : b₁ = b₂) : F b₁ →ₗ[ℝ] F b₂ := by
  cases h
  exact LinearMap.id

private lemma transportFiber_eq {B : Type} {F : B → Type}
    [∀ b, AddCommGroup (F b)] [∀ b, Module ℝ (F b)]
    {b₁ b₂ : B} (h : b₁ = b₂) (v : F b₁) :
    (⟨b₂, transportFiber h v⟩ : Bundle.TotalSpace (Fin r → ℝ) F) = ⟨b₁, v⟩ := by
  cases h
  rfl

private noncomputable def pbVBun (E : VBun) {R : TopCat.{0}} (f : R ⟶ E.base) : VBun where
  base := R
  rank := E.rank
  fiber := f.hom *ᵖ E.fiber
  fiberAdd x := E.fiberAdd (f.hom x)
  fiberMod x := E.fiberMod (f.hom x)
  fiberTop x := E.fiberTop (f.hom x)
  totalTop := Pullback.TotalSpace.topologicalSpace (Fin E.rank → ℝ) E.fiber f.hom
  fiberBundle :=
    letI : ∀ _x, Nonempty (E.fiber _x) := fun _x => ⟨0⟩
    FiberBundle.pullback f.hom
  vectorBundle :=
    letI : ∀ _x, AddCommMonoid (E.fiber _x) := fun _x => (E.fiberAdd _x).toAddCommMonoid
    VectorBundle.pullback ℝ f.hom

private noncomputable def pbProj (E : VBun) {R : TopCat.{0}} (f : R ⟶ E.base) :
    pbVBun E f ⟶ E where
  base := f
  fiberMap _ := LinearMap.id
  continuous_toTotalSpace := Pullback.continuous_lift (Fin E.rank → ℝ) E.fiber f.hom

private lemma pbProj_isStronglyCartesian (E : VBun) {R : TopCat.{0}} (f : R ⟶ E.base) :
    Functor.IsStronglyCartesian VBun.U f (pbProj E f) where
  toIsHomLift := IsHomLift.map VBun.U (pbProj E f)
  universal_property' {D} g φ' hφ' := by
    have hb : g ≫ f = φ'.base := @IsHomLift.eq_of_isHomLift _ _ _ _ VBun.U _ _ _ φ' hφ'
    have hx : ∀ x : D.base, φ'.base x = f (g x) := fun x =>
      (congrFun (congrArg DFunLike.coe (congrArg TopCat.Hom.hom hb)) x).symm
    let toFun :
        Bundle.TotalSpace (Fin D.rank → ℝ) D.fiber →
          Bundle.TotalSpace (Fin E.rank → ℝ) (f.hom *ᵖ E.fiber) :=
      fun p => ⟨g p.proj, transportFiber (hx p.proj) (φ'.fiberMap p.proj p.2)⟩
    have hlift : ∀ p, Bundle.Pullback.lift f.hom (toFun p) = VBun.Hom.toTotalSpace φ' p :=
      fun p => transportFiber_eq (hx p.proj) (φ'.fiberMap p.proj p.2)
    have hcont : Continuous toFun := by
      let _inst : TopologicalSpace (Bundle.TotalSpace (Fin E.rank → ℝ) (f.hom *ᵖ E.fiber)) :=
        Pullback.TotalSpace.topologicalSpace (Fin E.rank → ℝ) E.fiber f.hom
      rw [continuous_iff_le_induced, Pullback.TotalSpace.topologicalSpace, pullbackTopology_def,
        induced_inf, induced_compose, induced_compose]
      refine le_inf ?_ ?_
      · rw [← continuous_iff_le_induced]
        exact g.hom.continuous.comp (FiberBundle.continuous_proj (Fin D.rank → ℝ) D.fiber)
      · rw [← continuous_iff_le_induced]
        change Continuous (fun p => Bundle.Pullback.lift f.hom (toFun p))
        simp_rw [hlift]
        exact φ'.continuous_toTotalSpace
    let χ : D ⟶ pbVBun E f :=
      { base := g
        fiberMap := fun x => (transportFiber (hx x)).comp (φ'.fiberMap x)
        continuous_toTotalSpace := hcont }
    refine ⟨χ, ⟨IsHomLift.map VBun.U χ, ?_⟩, ?_⟩
    · exact hom_ext hb hlift
    · intro τ ⟨hτ1, hτ2⟩
      have hτb : τ.base = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ VBun.U _ _ _ τ hτ1).symm
      rcases τ with ⟨τb, τf, τc⟩
      dsimp at hτb
      subst τb
      congr 1
      funext x
      ext v
      have hcomp := congrArg (fun (h : D ⟶ E) => VBun.Hom.toTotalSpace h ⟨x, v⟩) hτ2
      have h1 :
          (⟨f (g x), τf x v⟩ : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber) =
          ⟨f (g x), χ.fiberMap x v⟩ := by
        calc (⟨f (g x), τf x v⟩ : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber)
            = VBun.Hom.toTotalSpace
                (({ base := g, fiberMap := τf, continuous_toTotalSpace := τc } :
                  D ⟶ pbVBun E f) ≫ pbProj E f) ⟨x, v⟩ := rfl
          _ = VBun.Hom.toTotalSpace φ' ⟨x, v⟩ := hcomp
          _ = (⟨f (g x), χ.fiberMap x v⟩ : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber) :=
              (hlift ⟨x, v⟩).symm
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp h1).2

private lemma U_isFibered : Functor.IsFibered VBun.U :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun E _ f =>
    ⟨pbVBun E f, pbProj E f, pbProj_isStronglyCartesian E f⟩

private noncomputable def trivVBun (B : TopCat.{0}) (n : ℕ) : VBun where
  base := B
  rank := n
  fiber := Bundle.Trivial B (Fin n → ℝ)
  fiberAdd _ := inferInstance
  fiberMod _ := inferInstance
  fiberTop _ := inferInstance
  totalTop := Bundle.Trivial.topologicalSpace B (Fin n → ℝ)
  fiberBundle := Bundle.Trivial.fiberBundle B (Fin n → ℝ)
  vectorBundle := Bundle.Trivial.vectorBundle ℝ B (Fin n → ℝ)

private lemma triv_toProd_continuous (B : TopCat.{0}) (n : ℕ) :
    Continuous (Bundle.TotalSpace.toProd B (Fin n → ℝ) :
      Bundle.TotalSpace (Fin n → ℝ) (trivVBun B n).fiber → B × (Fin n → ℝ)) := by
  change @Continuous (Bundle.TotalSpace (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ))) _
    (Bundle.Trivial.topologicalSpace B (Fin n → ℝ)) _ _
  exact (Bundle.Trivial.homeomorphProd B (Fin n → ℝ)).continuous

private lemma triv_continuous {D : VBun} {B : TopCat.{0}} {n : ℕ} (g : D.base ⟶ B)
    (m : ∀ x : D.base, D.fiber x →ₗ[ℝ] (Fin n → ℝ))
    (hm : Continuous fun p : Bundle.TotalSpace (Fin D.rank → ℝ) D.fiber =>
      (g p.proj, m p.proj p.2)) :
    Continuous fun p : Bundle.TotalSpace (Fin D.rank → ℝ) D.fiber =>
      (Bundle.TotalSpace.mk' (Fin n → ℝ) (g p.proj) (m p.proj p.2) :
        Bundle.TotalSpace (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ))) := by
  rw [(Bundle.Trivial.isInducing_toProd B (Fin n → ℝ)).continuous_iff]
  exact hm

private lemma not_opfibered :
    ¬ ∀ (E : VBun) (B' : TopCat.{0}) (f : VBun.U.obj E ⟶ B'),
      ∃ (E' : VBun) (φ : E ⟶ E'), Functor.IsCocartesian VBun.U f φ := by
  classical
  intro h
  let B₀ : TopCat.{0} := TopCat.of PUnit
  let B₁ : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) 1)
  let E₀ : VBun := trivVBun B₀ 1
  let E₁ : VBun := trivVBun B₁ 1
  let pt0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let pt1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  let f : B₀ ⟶ B₁ := TopCat.ofHom (ContinuousMap.const PUnit pt0)
  obtain ⟨E', φ, hφ⟩ := h E₀ B₁ f
  have hB' : E'.base = B₁ := @IsHomLift.codomain_eq _ _ _ _ VBun.U _ _ _ _ f φ hφ.toIsHomLift
  let toIcc : E'.base ⟶ B₁ := eqToHom hB'
  let toBase : B₁ ⟶ E'.base := eqToHom hB'.symm
  have hto_from : ∀ t, toIcc (toBase t) = t := fun t => by
    change (toBase ≫ toIcc) t = t
    simp [toBase, toIcc]
  have hfrom_to : ∀ x, toBase (toIcc x) = x := fun x => by
    change (toIcc ≫ toBase) x = x
    simp [toBase, toIcc]
  have hφbase : φ.base PUnit.unit = toBase pt0 := by
    have hfac : VBun.U.map φ = eqToHom rfl ≫ f ≫ eqToHom hB'.symm :=
      @IsHomLift.fac' _ _ _ _ VBun.U _ _ _ _ f φ hφ.toIsHomLift
    have hpt := congrArg (fun (g : B₀ ⟶ E'.base) => g PUnit.unit) hfac
    change φ.base PUnit.unit = toBase (f PUnit.unit) at hpt
    exact hpt
  by_cases hrank : E'.rank = 0
  · have hsub : ∀ x : E'.base, Subsingleton (E'.fiber x) := by
      intro x
      let e := trivializationAt (Fin E'.rank → ℝ) E'.fiber x
      have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
      let eqv : E'.fiber x ≃ₗ[ℝ] (Fin E'.rank → ℝ) := e.linearEquivAt ℝ x hx
      have : Subsingleton (Fin E'.rank → ℝ) := by rw [hrank]; infer_instance
      exact eqv.toEquiv.subsingleton
    let ψ : E₀ ⟶ E₁ :=
      { base := f
        fiberMap := fun _ => LinearMap.id
        continuous_toTotalSpace := triv_continuous (D := E₀) (B := B₁) (n := 1)
          f (fun _ => LinearMap.id) <| by
          have h0 := triv_toProd_continuous B₀ 1
          change Continuous fun p : Bundle.TotalSpace (Fin E₀.rank → ℝ) E₀.fiber =>
            (f (Bundle.TotalSpace.toProd B₀ (Fin 1 → ℝ) p).1,
              (Bundle.TotalSpace.toProd B₀ (Fin 1 → ℝ) p).2)
          exact (f.hom.continuous.comp (continuous_fst.comp h0)).prodMk
            (continuous_snd.comp h0) }
    have hψlift : Functor.IsHomLift VBun.U f ψ := IsHomLift.map VBun.U ψ
    obtain ⟨χ, ⟨_, hcomp⟩, _⟩ := @Functor.IsCocartesian.universal_property _ _ _ _ VBun.U _ _ _ _
      f φ hφ _ ψ hψlift
    have hv := congrArg (fun (m : E₀ ⟶ E₁) =>
      (VBun.Hom.toTotalSpace m ⟨PUnit.unit, fun _ => (1 : ℝ)⟩).2 0) hcomp
    have h0 : φ.fiberMap PUnit.unit (fun _ => (1 : ℝ)) = 0 := Subsingleton.elim _ _
    change χ.fiberMap (φ.base PUnit.unit) (φ.fiberMap PUnit.unit (fun _ => (1 : ℝ))) 0 =
      (1 : ℝ) at hv
    rw [h0, map_zero] at hv
    change (0 : ℝ) = 1 at hv
    norm_num at hv
  · have hpos : 0 < E'.rank := Nat.pos_of_ne_zero hrank
    let p₁ : E'.base := toBase pt1
    let triv := trivializationAt (Fin E'.rank → ℝ) E'.fiber p₁
    have hp₁ : p₁ ∈ triv.baseSet := mem_baseSet_trivializationAt _ _ p₁
    have hopen : IsOpen (toBase ⁻¹' triv.baseSet) :=
      triv.open_baseSet.preimage toBase.hom.continuous
    have hp1mem : pt1 ∈ toBase ⁻¹' triv.baseSet := by
      simp only [Set.mem_preimage, p₁, hp₁]
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hopen pt1 hp1mem
    let δ : ℝ := min ε (1 / 2)
    have hδpos : 0 < δ := lt_min hεpos (by norm_num)
    have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    have hmem_of_gt : ∀ x : E'.base, 1 - δ < (toIcc x).val → x ∈ triv.baseSet := by
      intro x hx
      have hball : toIcc x ∈ Metric.ball pt1 ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hx1 : (toIcc x).val ≤ 1 := (toIcc x).prop.2
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hx' := hεball hball
      rwa [Set.mem_preimage, hfrom_to] at hx'
    let β : E'.base → ℝ := fun x => max 0 (((toIcc x).val - (1 - δ / 2)) / (δ / 2))
    have hβ_cont : Continuous β := by
      refine continuous_const.max ?_
      exact (((continuous_subtype_val.comp toIcc.hom.continuous).sub continuous_const).div_const _)
    have hβ_p1 : β p₁ = 1 := by
      have hp1v : (toIcc p₁).val = 1 := by
        simp only [p₁, hto_from, pt1]
      dsimp only [β]
      rw [hp1v]
      have hne : δ / 2 ≠ 0 := by linarith
      rw [show (1 - (1 - δ / 2)) / (δ / 2) = 1 by field_simp; ring]
      norm_num
    have hβ_p0 : β (φ.base PUnit.unit) = 0 := by
      have hp0v : (toIcc (φ.base PUnit.unit)).val = 0 := by
        rw [hφbase, hto_from]
      dsimp only [β]
      rw [hp0v]
      have hle : (0 - (1 - δ / 2)) / (δ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact max_eq_left hle
    let fMap : ∀ x : E'.base, E'.fiber x →ₗ[ℝ] (Fin 1 → ℝ) := fun x =>
      if hx : x ∈ triv.baseSet then
        { toFun := fun v _ => β x * (triv ⟨x, v⟩).2 ⟨0, hpos⟩
          map_add' := fun v w => by
            ext i
            have hlin := (triv.linear ℝ hx).map_add v w
            have h2 := congrFun hlin ⟨0, hpos⟩
            simp [h2, mul_add]
          map_smul' := fun r v => by
            ext i
            have hlin := (triv.linear ℝ hx).map_smul r v
            have h2 := congrFun hlin ⟨0, hpos⟩
            simp [h2, mul_left_comm] }
      else 0
    have hfMap_notMem : ∀ x, x ∉ triv.baseSet → fMap x = 0 := fun x hx => dif_neg hx
    have htot_cont :
        Continuous fun p : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber =>
          (toIcc p.proj, fMap p.proj p.2) := by
      rw [continuous_iff_continuousAt]
      intro p
      let U₁ : Set (Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber) := triv.source
      let U₂ : Set (Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber) :=
        {q | (toIcc q.proj).val < 1 - δ / 2}
      have hU₁_open : IsOpen U₁ := triv.open_source
      have hU₂_open : IsOpen U₂ :=
        isOpen_Iio.preimage ((continuous_subtype_val.comp toIcc.hom.continuous).comp
          (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber))
      by_cases hp1 : p ∈ U₁
      · let g₁ : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber → B₁ × (Fin 1 → ℝ) :=
          fun q => (toIcc q.proj, fun _ => β q.proj * (triv q).2 ⟨0, hpos⟩)
        have hg₁_cont : ContinuousOn g₁ U₁ := by
          refine (toIcc.hom.continuous.comp
            (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber)).continuousOn.prodMk ?_
          refine continuousOn_pi.2 fun _ => ?_
          refine (hβ_cont.comp
            (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber)).continuousOn.mul ?_
          exact ((continuous_apply ⟨0, hpos⟩).comp continuous_snd).comp_continuousOn
            triv.continuousOn
        have hg₁_at : ContinuousAt g₁ p := hg₁_cont.continuousAt (hU₁_open.mem_nhds hp1)
        refine hg₁_at.congr ?_
        filter_upwards [hU₁_open.mem_nhds hp1] with q hq
        have hq_base : q.proj ∈ triv.baseSet := by rwa [← triv.mem_source]
        simp only [g₁, fMap, hq_base, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      · have hp2 : p ∈ U₂ := by
          change (toIcc p.proj).val < 1 - δ / 2
          have hp_not_base : p.proj ∉ triv.baseSet := fun hmem => hp1 (triv.mem_source.mpr hmem)
          have hle : (toIcc p.proj).val ≤ 1 - δ := by
            by_contra hgt
            exact hp_not_base (hmem_of_gt p.proj (lt_of_not_ge hgt))
          linarith
        let g₂ : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber → B₁ × (Fin 1 → ℝ) :=
          fun q => (toIcc q.proj, 0)
        have hg₂_at : ContinuousAt g₂ p :=
          ((toIcc.hom.continuous.comp
            (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber)).prodMk
            continuous_const).continuousAt
        refine hg₂_at.congr ?_
        filter_upwards [hU₂_open.mem_nhds hp2] with q (hq : (toIcc q.proj).val < 1 - δ / 2)
        have hβq : β q.proj = 0 :=
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        simp only [g₂]
        ext
        · rfl
        · by_cases hmem : q.proj ∈ triv.baseSet <;> simp [fMap, hβq, hmem]
    let u₁ : E' ⟶ E₁ :=
      { base := toIcc
        fiberMap := fMap
        continuous_toTotalSpace := triv_continuous toIcc fMap htot_cont }
    let u₂ : E' ⟶ E₁ :=
      { base := toIcc
        fiberMap := fun _ => 0
        continuous_toTotalSpace := triv_continuous toIcc (fun _ => 0) <|
          (toIcc.hom.continuous.comp
            (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber)).prodMk continuous_const }
    have hu₁_lift : Functor.IsHomLift VBun.U (𝟙 B₁) u₁ :=
      IsHomLift.of_fac' VBun.U (𝟙 B₁) u₁ hB' rfl <| by
        change toIcc = eqToHom hB' ≫ 𝟙 B₁ ≫ eqToHom (rfl : B₁ = B₁)
        rw [Category.id_comp, eqToHom_refl, Category.comp_id]
    have hu₂_lift : Functor.IsHomLift VBun.U (𝟙 B₁) u₂ :=
      IsHomLift.of_fac' VBun.U (𝟙 B₁) u₂ hB' rfl <| by
        change toIcc = eqToHom hB' ≫ 𝟙 B₁ ≫ eqToHom (rfl : B₁ = B₁)
        rw [Category.id_comp, eqToHom_refl, Category.comp_id]
    have hcomp_eq : φ ≫ u₁ = φ ≫ u₂ := by
      refine hom_ext (E₁ := E₀) (E₂ := E₁) rfl fun q => ?_
      have hq : q.proj = PUnit.unit := PUnit.ext _ _
      simp only [VBun.Hom.toTotalSpace, CategoryStruct.comp, LinearMap.comp_apply, u₁, u₂]
      rw [hq]
      have h0 : fMap (φ.base PUnit.unit) = 0 := by
        by_cases hmem : φ.base PUnit.unit ∈ triv.baseSet
        · ext v i
          simp [fMap, hmem, hβ_p0]
        · exact hfMap_notMem _ hmem
      rw [h0]
      congr 1
    have hcomp_lift : Functor.IsHomLift VBun.U f (φ ≫ u₁) := by
      have h1 : Functor.IsHomLift VBun.U (f ≫ 𝟙 B₁) (φ ≫ u₁) :=
        @IsHomLift.comp _ _ _ _ VBun.U _ _ _ _ _ _ f (𝟙 B₁) φ u₁ hφ.toIsHomLift hu₁_lift
      simpa using h1
    obtain ⟨_, _, huniq⟩ := @Functor.IsCocartesian.universal_property _ _ _ _ VBun.U _ _ _ _
      f φ hφ _ (φ ≫ u₁) hcomp_lift
    have hu_eq : u₁ = u₂ := by
      have h1 := huniq u₁ ⟨hu₁_lift, rfl⟩
      have h2 := huniq u₂ ⟨hu₂_lift, hcomp_eq.symm⟩
      exact h1.trans h2.symm
    have : ∀ x, Nonempty (E'.fiber x) := fun x => ⟨0⟩
    let v₁ : E'.fiber p₁ := triv.symm p₁ (fun _ => 1)
    have hv₁ := congrArg (fun (m : E' ⟶ E₁) => m.fiberMap p₁ v₁ 0) hu_eq
    have htriv_v₁ : (triv ⟨p₁, v₁⟩).2 = fun _ => 1 := by
      have := congrArg Prod.snd (triv.apply_mk_symm hp₁ (fun _ => (1 : ℝ)))
      simpa [v₁] using this
    dsimp only [u₁, u₂, fMap] at hv₁
    rw [dif_pos hp₁] at hv₁
    change β p₁ * (triv ⟨p₁, v₁⟩).2 ⟨0, hpos⟩ = 0 at hv₁
    rw [htriv_v₁, hβ_p1] at hv₁
    norm_num at hv₁

end MO495171

theorem OMA.solution : type_of% @OMA.S_mo_495171.main :=
  ⟨MO495171.U_isFibered, MO495171.not_opfibered⟩
