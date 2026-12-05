import OMAStatements.S_mo_295364

open scoped Manifold ContDiff Topology

namespace Mo295364Proof

private lemma secondCountableTopology_of_isOpenMap_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    SecondCountableTopology Y := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨⟨(fun U ↦ f '' U) '' B, hB_count.image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ ⟨U, hU, rfl⟩
    exact hf_open U (hB_basis.isOpen hU)
  · intro y V hy hV
    obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨U, hUB, hxU, hUV⟩ :=
      hB_basis.exists_subset_of_mem_open (show x ∈ f ⁻¹' V from hy) (hV.preimage hf_cont)
    exact ⟨f '' U, ⟨U, hUB, rfl⟩, Set.mem_image_of_mem f hxU, Set.image_subset_iff.mpr hUV⟩

private lemma discreteTopology_comap_of_injective_continuous
    {H G : Type*} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    {ι : H →* G} (hι_inj : Function.Injective ι) (hι_cont : Continuous ι)
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap ι) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let f : Γ.comap ι → Γ := fun y ↦ ⟨ι y.1, y.2⟩
  have hf_cont : Continuous f := (hι_cont.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun a b h ↦
    Subtype.ext (hι_inj (congrArg Subtype.val h))
  have hpre : f ⁻¹' {f x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hf_inj.eq_iff
  rw [← hpre]
  exact (isOpen_discrete {f x}).preimage hf_cont

private lemma isLocalHomeomorph_quotientMk
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have : ProperlyDiscontinuousSMul Γ G :=
    properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap.isLocalHomeomorph

private lemma contDiffOn_trans_of_localInverse
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    {s₁ s₂ : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Γ G) G}
    (hs₁ : ∀ q ∈ s₁.source, Quotient.mk (MulAction.orbitRel Γ G) (s₁ q) = q)
    (hs₂ : ∀ q ∈ s₂.source, Quotient.mk (MulAction.orbitRel Γ G) (s₂ q) = q)
    {e₁ e₂ : OpenPartialHomeomorph G E}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G) :
    ContDiffOn ℝ ∞ ((s₁.trans e₁).symm.trans (s₂.trans e₂))
      ((s₁.trans e₁).symm.trans (s₂.trans e₂)).source := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set p : G → MulAction.orbitRel.Quotient Γ G := Quotient.mk (MulAction.orbitRel Γ G)
  set T : OpenPartialHomeomorph E E := (s₁.trans e₁).symm.trans (s₂.trans e₂)
  intro u hu
  have hu_e₁ : u ∈ e₁.target := hu.1.1
  have hy_s₁ : e₁.symm u ∈ s₁.target := hu.1.2
  have hq_s₂ : s₁.symm (e₁.symm u) ∈ s₂.source := hu.2.1
  have hz_e₂ : s₂ (s₁.symm (e₁.symm u)) ∈ e₂.source := hu.2.2
  set y : G := e₁.symm u
  set q : MulAction.orbitRel.Quotient Γ G := s₁.symm y
  set z : G := s₂ q
  have hs₁_symm_eq : ∀ w ∈ s₁.target, p w = s₁.symm w := fun w hw ↦ by
    have := hs₁ (s₁.symm w) (s₁.map_target hw)
    rwa [s₁.right_inv hw] at this
  have hpy : p y = q := hs₁_symm_eq y hy_s₁
  have hpz : p z = p y := (hs₂ q hq_s₂).trans hpy.symm
  obtain ⟨γ, hγ⟩ := (MulAction.orbitRel_apply (G := Γ) (α := G)).mp (Quotient.exact hpz)
  change (γ : G) * y = z at hγ
  have hγ_open : IsOpen ({γ} : Set Γ) := isOpen_discrete {γ}
  rw [isOpen_induced_iff] at hγ_open
  obtain ⟨V, hV_open, hV_eq⟩ := hγ_open
  have hV_iff : ∀ g : Γ, (g : G) ∈ V ↔ g = γ := fun g ↦ by
    have := Set.ext_iff.mp hV_eq g
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using this
  let W : Set G := s₁.target ∩ p ⁻¹' s₂.source
  have hW_open : IsOpen W := s₁.open_target.inter (s₂.open_source.preimage continuous_quotient_mk')
  have hyW : y ∈ W := ⟨hy_s₁, by show p y ∈ s₂.source; rwa [hpy]⟩
  let φ : G → G := fun w ↦ s₂ (p w) * w⁻¹
  have hφ_cont : ContinuousOn φ W := by
    have h1 : ContinuousOn (s₂ ∘ p) W :=
      s₂.continuousOn_toFun.comp continuous_quotient_mk'.continuousOn Set.inter_subset_right
    exact h1.mul continuous_inv.continuousOn
  have hφy : φ y ∈ V := by
    have : φ y = (γ : G) := by
      show s₂ (p y) * y⁻¹ = (γ : G)
      rw [hpy]
      change z * y⁻¹ = (γ : G)
      rw [← hγ, mul_inv_cancel_right]
    rw [this]
    exact (hV_iff γ).mpr rfl
  let W' : Set G := W ∩ φ ⁻¹' V
  have hW'_open : IsOpen W' := hφ_cont.isOpen_inter_preimage hW_open hV_open
  have hyW' : y ∈ W' := ⟨hyW, hφy⟩
  have hW'_eq : ∀ w ∈ W', s₂ (s₁.symm w) = (γ : G) * w := by
    intro w hw
    have hpw_s₂ : p w ∈ s₂.source := hw.1.2
    have hpw_eq : p (s₂ (p w)) = p w := hs₂ (p w) hpw_s₂
    obtain ⟨g, hg⟩ :=
      (MulAction.orbitRel_apply (G := Γ) (α := G)).mp (Quotient.exact hpw_eq)
    change (g : G) * w = s₂ (p w) at hg
    have hgV : (g : G) ∈ V := by
      have : φ w = (g : G) := by
        show s₂ (p w) * w⁻¹ = (g : G)
        rw [← hg, mul_inv_cancel_right]
      rw [← this]
      exact hw.2
    have hg_eq : g = γ := (hV_iff g).mp hgV
    rw [← hs₁_symm_eq w hw.1.1, ← hg, hg_eq]
  let U : Set E := T.source ∩ (e₁.target ∩ e₁.symm ⁻¹' W')
  have hU_open : IsOpen U := T.open_source.inter (e₁.symm.isOpen_inter_preimage hW'_open)
  have huU : u ∈ U := ⟨hu, hu_e₁, hyW'⟩
  have hT_eq : Set.EqOn T (fun v ↦ e₂ ((γ : G) * e₁.symm v)) U := by
    intro v hv
    show e₂ (s₂ (s₁.symm (e₁.symm v))) = e₂ ((γ : G) * e₁.symm v)
    rw [hW'_eq (e₁.symm v) hv.2.2]
  have hsmooth : ContDiffAt ℝ ∞ (fun v ↦ e₂ ((γ : G) * e₁.symm v)) u := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁.symm u :=
      contMDiffAt_symm_of_mem_maximalAtlas he₁ hu_e₁
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w : G ↦ (γ : G) * w) (e₁.symm u) :=
      contMDiff_mul_left.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂ ((γ : G) * e₁.symm u) :=
      contMDiffAt_of_mem_maximalAtlas he₂ (by simpa only [y, hγ] using hz_e₂)
    exact contMDiffAt_iff_contDiffAt.mp ((h3.comp _ h2).comp u h1)
  exact (hsmooth.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU_open.mem_nhds huU, hT_eq⟩)).contDiffWithinAt

private lemma quotientIsManifold
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    letI := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
    IsManifold 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) := by
  let _ := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) ?_
  rintro e₁ e₂ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
  have hp := isLocalHomeomorph_quotientMk (E := E) Γ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ] using
    contDiffOn_trans_of_localInverse (E := E) Γ
      (fun q hq ↦ hp.apply_localInverseAt_of_mem hq)
      (fun q hq ↦ hp.apply_localInverseAt_of_mem hq)
      (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _)

private lemma localInverse_trans_mem_maximalAtlas
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    {s : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Γ G) G}
    (hs : ∀ q ∈ s.source, Quotient.mk (MulAction.orbitRel Γ G) (s q) = q)
    {φ : OpenPartialHomeomorph G E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G) :
    letI := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
    s.trans φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) := by
  let _ := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
  rintro e' ⟨q', rfl⟩
  have hp := isLocalHomeomorph_quotientMk (E := E) Γ
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using
        contDiffOn_trans_of_localInverse (E := E) Γ hs
          (fun q hq ↦ hp.apply_localInverseAt_of_mem hq) hφ (IsManifold.chart_mem_maximalAtlas _)
    · simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        contDiffOn_trans_of_localInverse (E := E) Γ
          (fun q hq ↦ hp.apply_localInverseAt_of_mem hq) hs (IsManifold.chart_mem_maximalAtlas _) hφ
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using
        contDiffOn_trans_of_localInverse (E := E) Γ
          (fun q hq ↦ hp.apply_localInverseAt_of_mem hq) hs (IsManifold.chart_mem_maximalAtlas _) hφ
    · simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        contDiffOn_trans_of_localInverse (E := E) Γ hs
          (fun q hq ↦ hp.apply_localInverseAt_of_mem hq) hφ (IsManifold.chart_mem_maximalAtlas _)

end Mo295364Proof

theorem OMA.solution : type_of% @OMA.S_mo_295364.main := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ Γ _ _ F _ _ _ H _ _ _ _ _ _ _ ι hι_inj hι_imm
  have hι_cont : Continuous ι := hι_imm.contMDiff.continuous
  let ΓH : Subgroup H := Γ.comap ι
  have : DiscreteTopology ΓH :=
    Mo295364Proof.discreteTopology_comap_of_injective_continuous hι_inj hι_cont Γ
  have : IsTopologicalGroup H := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  have : IsClosed (ΓH : Set H) := Subgroup.isClosed_of_discrete
  have : T2Space (MulAction.orbitRel.Quotient ΓH H) :=
    t2Space_quotient_mulAction_of_properSMul
  have hq : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel ΓH H)) :=
    Mo295364Proof.isLocalHomeomorph_quotientMk (E := F) ΓH
  have hp : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ G)) :=
    Mo295364Proof.isLocalHomeomorph_quotientMk (E := E) Γ
  have : SecondCountableTopology (MulAction.orbitRel.Quotient ΓH H) :=
    Mo295364Proof.secondCountableTopology_of_isOpenMap_surjective
      hq.continuous hq.isOpenMap Quotient.mk_surjective
  let cN : ChartedSpace F (MulAction.orbitRel.Quotient ΓH H) :=
    OMA.S_mo_295364.quotientChartedSpace (E := F) ΓH
  have hN_mfld : @IsManifold ℝ _ F _ _ F _ 𝓘(ℝ, F) ∞ (MulAction.orbitRel.Quotient ΓH H) _ cN :=
    Mo295364Proof.quotientIsManifold (E := F) ΓH
  let bar_p : MulAction.orbitRel.Quotient ΓH H → MulAction.orbitRel.Quotient Γ G :=
    Quotient.lift (fun h ↦ Quotient.mk (MulAction.orbitRel Γ G) (ι h)) (by
      intro h₁ h₂ hrel
      obtain ⟨γ, hγ⟩ := (MulAction.orbitRel_apply (G := ΓH) (α := H)).mp hrel
      change (γ : H) * h₂ = h₁ at hγ
      apply Quotient.sound
      exact (MulAction.orbitRel_apply (G := Γ) (α := G)).mpr ⟨⟨ι γ, γ.2⟩, by
        change ι γ * ι h₂ = ι h₁
        rw [← map_mul, hγ]⟩)
  have hbar_inj : Function.Injective bar_p := by
    intro q₁ q₂ hEq
    obtain ⟨h₁, rfl⟩ := Quotient.mk_surjective q₁
    obtain ⟨h₂, rfl⟩ := Quotient.mk_surjective q₂
    obtain ⟨γ, hγ⟩ :=
      (MulAction.orbitRel_apply (G := Γ) (α := G)).mp (Quotient.exact hEq)
    change (γ : G) * ι h₂ = ι h₁ at hγ
    apply Quotient.sound
    have hmem : h₁ * h₂⁻¹ ∈ ΓH := by
      change ι (h₁ * h₂⁻¹) ∈ Γ
      rw [map_mul, map_inv, ← hγ, mul_inv_cancel_right]
      exact γ.2
    exact (MulAction.orbitRel_apply (G := ΓH) (α := H)).mpr ⟨⟨h₁ * h₂⁻¹, hmem⟩, by
      change h₁ * h₂⁻¹ * h₂ = h₁
      exact inv_mul_cancel_right h₁ h₂⟩
  have hbar_range : Set.range bar_p = Quotient.mk (MulAction.orbitRel Γ G) '' Set.range ι := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨h, rfl⟩ := Quotient.mk_surjective q
      exact ⟨ι h, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨Quotient.mk (MulAction.orbitRel ΓH H) h, rfl⟩
  let _ : ChartedSpace E (MulAction.orbitRel.Quotient Γ G) :=
    OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    MulAction.orbitRel.Quotient ΓH H, inferInstance, inferInstance, inferInstance,
    cN, hN_mfld, bar_p, hbar_inj, ?_, hbar_range⟩
  let _ : ChartedSpace F (MulAction.orbitRel.Quotient ΓH H) := cN
  refine ⟨hι_imm.complement, inferInstance, inferInstance, fun x ↦ ?_⟩
  obtain ⟨h, rfl⟩ := Quotient.mk_surjective x
  have hι_at := hι_imm.isImmersionOfComplement_complement h
  set φ := hι_at.domChart
  set ψ := hι_at.codChart
  set sH := hq.localInverseAt h
  set sG := hp.localInverseAt (ι h)
  let U : Set H := φ.source ∩ sH.target ∩ ι ⁻¹' sG.target
  have hU_open : IsOpen U :=
    (φ.open_source.inter sH.open_target).inter (sG.open_target.preimage hι_cont)
  have hhU : h ∈ U :=
    ⟨⟨hι_at.mem_domChart_source, hq.self_mem_localInverseAt_target⟩,
      hp.self_mem_localInverseAt_target⟩
  let φ' : OpenPartialHomeomorph H F := φ.restr U
  have hφ'_source : φ'.source = U := by
    rw [OpenPartialHomeomorph.restr_source, hU_open.interior_eq]
    exact Set.inter_eq_right.mpr (Set.inter_subset_left.trans Set.inter_subset_left)
  have hφ'_mem : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ H :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, F)) hι_at.domChart_mem_maximalAtlas hU_open
  let domChart := sH.trans φ'
  let codChart := sG.trans ψ
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ (MulAction.orbitRel.Quotient ΓH H) :=
    Mo295364Proof.localInverse_trans_mem_maximalAtlas (E := F) ΓH
      (fun q hqm ↦ hq.apply_localInverseAt_of_mem hqm) hφ'_mem
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) :=
    Mo295364Proof.localInverse_trans_mem_maximalAtlas (E := E) Γ
      (fun q hqm ↦ hp.apply_localInverseAt_of_mem hqm) hι_at.codChart_mem_maximalAtlas
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts hι_at.equiv domChart codChart
    ⟨hq.apply_self_mem_localInverseAt_source, by
      simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
      rw [hq.localInverseAt_apply_self, hφ'_source]
      exact hhU⟩
    ⟨hp.apply_self_mem_localInverseAt_source, by
      simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
      change sG (Quotient.mk (MulAction.orbitRel Γ G) (ι h)) ∈ ψ.source
      rw [hp.localInverseAt_apply_self]
      exact hι_at.mem_codChart_source⟩
    hdom_mem hcod_mem ?_ ?_
  · intro y hy
    have hy_sH : y ∈ sH.source := hy.1
    have hsy_U : sH y ∈ U := by
      rw [← hφ'_source]
      exact hy.2
    have hbar_y : bar_p y = Quotient.mk (MulAction.orbitRel Γ G) (ι (sH y)) := by
      conv_lhs => rw [← hq.apply_localInverseAt_of_mem hy_sH]
      rfl
    have hι_sG : ι (sH y) ∈ sG.target := hsy_U.2
    have hbar_in_sG : bar_p y ∈ sG.source := by
      rw [hbar_y]
      have := sG.map_target hι_sG
      rwa [hp.localInverseAt_symm (ι h)] at this
    have hsG_bar : sG (bar_p y) = ι (sH y) := by
      rw [hbar_y]
      have := sG.right_inv hι_sG
      rwa [hp.localInverseAt_symm (ι h)] at this
    refine ⟨hbar_in_sG, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hsG_bar]
    exact hι_at.source_subset_preimage_source hsy_U.1.1
  · intro v hv
    have hv_target : v ∈ domChart.target := by
      simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq, Set.range_id,
        Set.inter_univ] using hv
    have hφ'v_U : φ'.symm v ∈ U := by
      rw [← hφ'_source]
      exact φ'.map_target hv_target.1
    have hv_φ_target : v ∈ (φ.extend 𝓘(ℝ, F)).target := by
      simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq, Set.range_id,
        Set.inter_univ] using hv_target.1.1
    have hφ'v_eq : φ'.symm v = φ.symm v := rfl
    have hdom_symm : domChart.symm v = Quotient.mk (MulAction.orbitRel ΓH H) (φ.symm v) := by
      change sH.symm (φ'.symm v) = _
      rw [hq.localInverseAt_symm h, hφ'v_eq]
    have hι_sG : ι (φ.symm v) ∈ sG.target := hφ'v_eq ▸ hφ'v_U.2
    have hsG_p : sG (Quotient.mk (MulAction.orbitRel Γ G) (ι (φ.symm v))) = ι (φ.symm v) := by
      have := sG.right_inv hι_sG
      rwa [hp.localInverseAt_symm (ι h)] at this
    have hbar_v : bar_p (Quotient.mk (MulAction.orbitRel ΓH H) (φ.symm v)) =
        Quotient.mk (MulAction.orbitRel Γ G) (ι (φ.symm v)) := rfl
    have hw := hι_at.writtenInCharts hv_φ_target
    simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, hdom_symm, hbar_v, codChart,
      OpenPartialHomeomorph.trans_apply, hsG_p] using hw
