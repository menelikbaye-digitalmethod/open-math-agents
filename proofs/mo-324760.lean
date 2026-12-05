import OMAStatements.S_mo_324760

open scoped Manifold ContDiff Function
open MeasureTheory Set Filter

namespace OMA.S_mo_324760_Proof

open OMA.S_mo_324760

private lemma transition_differentiableAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {z : ℂ} (hz : z ∈ (e₁.symm.trans e₂).source) :
    DifferentiableAt ℂ (e₂ ∘ e₁.symm) z := by
  have hcomp : e₁.symm.trans e₂ ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas he₁ he₂
  have hcd : ContDiffOn ℂ ω (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_trans] using hcomp.1
  exact (hcd.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hz)).differentiableAt (by simp)

private lemma transition_hasFDerivAt_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {z : ℂ} (hz : z ∈ (e₁.symm.trans e₂).source) :
    HasFDerivAt (e₂ ∘ e₁.symm)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (e₂ ∘ e₁.symm) z)).restrictScalars ℝ) z := by
  have hd : DifferentiableAt ℂ (e₂ ∘ e₁.symm) z := transition_differentiableAt he₁ he₂ hz
  have h1 := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert h1 using 1

private lemma transition_differentiableOn_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M) :
    DifferentiableOn ℝ (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := fun _ hz =>
  (transition_hasFDerivAt_real he₁ he₂ hz).differentiableAt.differentiableWithinAt

private lemma abs_det_toSpanSingleton_restrictScalars (c : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = ‖c‖ ^ 2 := by
  have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  rw [hdet, abs_of_nonneg (sq_nonneg ‖c‖)]

private lemma transition_image_ae_eq {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {s t : Set ℂ} (hs : s ⊆ (e₁.symm.trans e₂).source) (hts : t ⊆ s)
    (hdiff : volume (s \ t) = 0) :
    (e₂ ∘ e₁.symm) '' t =ᵐ[volume] (e₂ ∘ e₁.symm) '' s := by
  have hsub : s \ t ⊆ (e₁.symm.trans e₂).source := sdiff_subset.trans hs
  have hnull : volume ((e₂ ∘ e₁.symm) '' (s \ t)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((transition_differentiableOn_real he₁ he₂).mono hsub) hdiff
  have hunion : s = t ∪ (s \ t) := (union_sdiff_cancel hts).symm
  rw [hunion, image_union]
  exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)).symm

private lemma transition_nullMeasurable_image {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {s : Set ℂ} (hs_sub : s ⊆ (e₁.symm.trans e₂).source)
    (hs_meas : NullMeasurableSet s volume) :
    NullMeasurableSet ((e₂ ∘ e₁.symm) '' s) volume :=
  nullMeasurable_image_of_fderivWithin volume hs_meas
    (fun _ hz => (transition_hasFDerivAt_real he₁ he₂ (hs_sub hz)).hasFDerivWithinAt)
    ((e₁.symm.trans e₂).injOn.mono hs_sub)

private lemma transition_integral_image {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {s : Set ℂ} (hs_sub : s ⊆ (e₁.symm.trans e₂).source)
    (hs_meas : NullMeasurableSet s volume) (g h : ℂ → ℂ)
    (hgh : ∀ z ∈ s, ((‖deriv (e₂ ∘ e₁.symm) z‖ ^ 2 : ℝ) : ℂ) * g (e₂ (e₁.symm z)) = h z) :
    ∫ w in (e₂ ∘ e₁.symm) '' s, g w = ∫ z in s, h z := by
  rcases hs_meas.exists_measurable_subset_ae_eq with ⟨t, hts, ht_meas, hteq⟩
  have hdiff : volume (s \ t) = 0 := (ae_eq_set.mp hteq).2
  have himg_ae : (e₂ ∘ e₁.symm) '' t =ᵐ[volume] (e₂ ∘ e₁.symm) '' s :=
    transition_image_ae_eq he₁ he₂ hs_sub hts hdiff
  rw [← setIntegral_congr_set himg_ae, ← setIntegral_congr_set hteq]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ht_meas
    (fun _ hz => (transition_hasFDerivAt_real he₁ he₂ (hs_sub (hts hz))).hasFDerivWithinAt)
    ((e₁.symm.trans e₂).injOn.mono (hts.trans hs_sub))]
  refine setIntegral_congr_fun ht_meas fun z hz => ?_
  rw [abs_det_toSpanSingleton_restrictScalars, Complex.real_smul]
  exact hgh z (hts hz)

private lemma transition_integrableOn_of_image {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ}
    (he₁ : e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    (he₂ : e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {s : Set ℂ} (hs_sub : s ⊆ (e₁.symm.trans e₂).source)
    (hs_meas : NullMeasurableSet s volume) {g h : ℂ → ℂ}
    (hg : IntegrableOn g ((e₂ ∘ e₁.symm) '' s) volume)
    (hgh : ∀ z ∈ s, ((‖deriv (e₂ ∘ e₁.symm) z‖ ^ 2 : ℝ) : ℂ) * g (e₂ (e₁.symm z)) = h z) :
    IntegrableOn h s volume := by
  rcases hs_meas.exists_measurable_subset_ae_eq with ⟨t, hts, ht_meas, hteq⟩
  have hdiff : volume (s \ t) = 0 := (ae_eq_set.mp hteq).2
  have himg_ae : (e₂ ∘ e₁.symm) '' t =ᵐ[volume] (e₂ ∘ e₁.symm) '' s :=
    transition_image_ae_eq he₁ he₂ hs_sub hts hdiff
  have hg' : IntegrableOn g ((e₂ ∘ e₁.symm) '' t) volume := hg.congr_set_ae himg_ae
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ht_meas
    (fun _ hz => (transition_hasFDerivAt_real he₁ he₂ (hs_sub (hts hz))).hasFDerivWithinAt)
    ((e₁.symm.trans e₂).injOn.mono (hts.trans hs_sub)) g).mp hg'
  have h2 : IntegrableOn h t volume := by
    refine h1.congr_fun (fun z hz => ?_) ht_meas
    dsimp only
    rw [abs_det_toSpanSingleton_restrictScalars, Complex.real_smul]
    exact hgh z (hts hz)
  exact h2.congr_set_ae hteq.symm

private lemma image_inter_eq_transition_image {M : Type*} [TopologicalSpace M]
    (e₁ e₂ : OpenPartialHomeomorph M ℂ) {S : Set M} (hS : S ⊆ e₁.source) :
    e₂ '' (e₂.source ∩ S) = (e₂ ∘ e₁.symm) '' (e₁ '' S ∩ (e₁.symm.trans e₂).source) := by
  ext w
  constructor
  · rintro ⟨p, ⟨hp₂, hpS⟩, rfl⟩
    refine ⟨e₁ p, ⟨⟨p, hpS, rfl⟩, ?_⟩, ?_⟩
    · refine ⟨e₁.map_source (hS hpS), ?_⟩
      simpa [e₁.left_inv (hS hpS)] using hp₂
    · simp [Function.comp_apply, e₁.left_inv (hS hpS)]
  · rintro ⟨z, ⟨⟨p, hpS, rfl⟩, hz⟩, rfl⟩
    have hp₁ : p ∈ e₁.source := hS hpS
    have hp₂ : p ∈ e₂.source := by
      have := hz.2
      simpa [e₁.left_inv hp₁] using this
    exact ⟨p, ⟨hp₂, hpS⟩, by simp [Function.comp_apply, e₁.left_inv hp₁]⟩

private lemma integrableOn_weighted_chart {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_sub : tsupport f ⊆ e.source) (η : TopForm M) :
    IntegrableOn (fun z => (f (e.symm z) : ℂ) * η.coeff e z) e.target volume := by
  set C : Set ℂ := e '' tsupport f
  have hC_compact : IsCompact C :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono hf_sub)
  have hC_sub : C ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hf_sub hp)
  have hcont : ContinuousOn (fun z => (f (e.symm z) : ℂ) * η.coeff e z) e.target := by
    have h1 : ContinuousOn (fun z => (f (e.symm z) : ℂ)) e.target :=
      Complex.continuous_ofReal.comp_continuousOn (hf_cont.comp_continuousOn e.continuousOn_symm)
    have h2 : ContinuousOn (η.coeff e) e.target := (η.contDiffOn e he).continuousOn
    exact h1.mul h2
  have hIntC : IntegrableOn (fun z => (f (e.symm z) : ℂ) * η.coeff e z) C volume :=
    (hcont.mono hC_sub).integrableOn_compact hC_compact
  have hIntDiff : IntegrableOn (fun z => (f (e.symm z) : ℂ) * η.coeff e z) (e.target \ C) volume := by
    have hzero : EqOn (fun z => (f (e.symm z) : ℂ) * η.coeff e z) 0 (e.target \ C) := by
      intro z ⟨hz_tgt, hz_notC⟩
      have hnot : e.symm z ∉ tsupport f := by
        intro hmem
        exact hz_notC ⟨e.symm z, hmem, e.right_inv hz_tgt⟩
      have hf0 : f (e.symm z) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
      simp [hf0]
    exact (integrableOn_zero (μ := volume) (s := e.target \ C)).congr_fun hzero.symm
      (e.open_target.sdiff hC_compact.isClosed).measurableSet
  have hunion : e.target = C ∪ (e.target \ C) := (union_sdiff_cancel hC_sub).symm
  rw [hunion]
  exact hIntC.union hIntDiff

private lemma integrableOn_extend_zero_on_diff {S O : Set ℂ} (hS : NullMeasurableSet S volume)
    (hO : IsOpen O) {g : ℂ → ℂ} (hIO : IntegrableOn g (S ∩ O) volume)
    (hzero : ∀ z ∈ S \ O, g z = 0) :
    IntegrableOn g S volume := by
  have hDiff_meas : NullMeasurableSet (S ∩ Oᶜ) volume :=
    hS.inter hO.measurableSet.compl.nullMeasurableSet
  have hDiff_int : IntegrableOn g (S ∩ Oᶜ) volume := by
    have hae : (0 : ℂ → ℂ) =ᵐ[volume.restrict (S ∩ Oᶜ)] g := by
      filter_upwards [ae_restrict_mem₀ hDiff_meas] with z hz
      exact (hzero z hz).symm
    exact (integrableOn_zero (μ := volume) (s := S ∩ Oᶜ)).congr_fun_ae hae
  have hunion : S = (S ∩ O) ∪ (S ∩ Oᶜ) := (inter_union_compl S O).symm
  rw [hunion]
  exact hIO.union hDiff_int

private lemma setIntegral_extend_zero_on_diff {S O : Set ℂ} (hO : IsOpen O)
    {g : ℂ → ℂ} (hInt : IntegrableOn g S volume) (hzero : ∀ z ∈ S \ O, g z = 0) :
    ∫ z in S ∩ O, g z = ∫ z in S, g z := by
  have h1 : (volume.restrict S).restrict O = volume.restrict (S ∩ O) := by
    rw [Measure.restrict_restrict hO.measurableSet, inter_comm]
  have h2 : (volume.restrict S).restrict Oᶜ = volume.restrict (S ∩ Oᶜ) := by
    rw [Measure.restrict_restrict hO.measurableSet.compl, inter_comm]
  have hadd := integral_add_compl hO.measurableSet hInt
  rw [h1, h2] at hadd
  have h0 : ∫ z in S ∩ Oᶜ, g z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => hzero z hz
  rw [h0, add_zero] at hadd
  exact hadd

end OMA.S_mo_324760_Proof

theorem OMA.solution : type_of% @OMA.S_mo_324760.main := by
  intro M ι κ _ _ _ _ _ _ φ ψ ρ η V hφ_atlas hφ_cover hψ_atlas hρ_sub hV_sub hV_meas hV_disj
    hV_cover
  open OMA.S_mo_324760 OMA.S_mo_324760_Proof in
  have hfin : {k : κ | (Function.support (ρ k) ∩ Set.univ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  set K : Finset κ := hfin.toFinset
  have hρ_zero_of_notMem : ∀ k ∉ K, ∀ p : M, ρ k p = 0 := by
    intro k hk p
    by_contra hne
    exact hk (hfin.mem_toFinset.mpr ⟨p, hne, mem_univ p⟩)
  have hρ_sum_eq_one : ∀ p : M, ∑ k ∈ K, ρ k p = 1 := by
    intro p
    rw [← ρ.sum_eq_one (mem_univ p)]
    symm
    exact finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra hkK
      exact hk (hρ_zero_of_notMem k hkK p)
  let G : κ → ℂ → ℂ := fun k w => ((ρ k ((ψ k).symm w) : ℝ) : ℂ) * η.coeff (ψ k) w
  let H : κ → ι → ℂ → ℂ := fun k m z => ((ρ k ((φ m).symm z) : ℝ) : ℂ) * η.coeff (φ m) z
  let A : κ → ι → Set ℂ := fun k m => (ψ k) '' ((ψ k).source ∩ V m)
  let B : κ → ι → Set ℂ := fun k m => (φ m '' V m) ∩ ((φ m).symm.trans (ψ k)).source
  have hpart : OMA.S_mo_324760.partitionIntegral ψ ρ η =
      (-2 * Complex.I) * ∑ k ∈ K, ∫ w in (ψ k).target, G k w := by
    rw [OMA.S_mo_324760.partitionIntegral, finsum_eq_sum_of_support_subset _ (s := K)]
    · simp_rw [OMA.S_mo_324760.weightedChartIntegral, ← Finset.mul_sum]
      rfl
    · intro k hk
      by_contra hkK
      apply hk
      simp [OMA.S_mo_324760.weightedChartIntegral, hρ_zero_of_notMem k hkK]
  rw [hpart]
  have hmain : HasSum (fun m => ∫ z in φ m '' V m, η.coeff (φ m) z)
      (∑ k ∈ K, ∫ w in (ψ k).target, G k w) := by
    have hG_int : ∀ k, IntegrableOn (G k) (ψ k).target volume := fun k =>
      OMA.S_mo_324760_Proof.integrableOn_weighted_chart (hψ_atlas k) (ρ k).2.continuous (hρ_sub k) η
    have hA_eq : ∀ k m, A k m = (ψ k ∘ (φ m).symm) '' B k m := fun k m =>
      OMA.S_mo_324760_Proof.image_inter_eq_transition_image (φ m) (ψ k) (hV_sub m)
    have hB_meas : ∀ k m, NullMeasurableSet (B k m) volume := fun k m =>
      (hV_meas m).inter ((φ m).symm.trans (ψ k)).open_source.measurableSet.nullMeasurableSet
    have hA_meas : ∀ k m, NullMeasurableSet (A k m) volume := fun k m => by
      rw [hA_eq k m]
      exact OMA.S_mo_324760_Proof.transition_nullMeasurable_image (hφ_atlas m) (hψ_atlas k)
        inter_subset_right (hB_meas k m)
    have hA_sub : ∀ k m, A k m ⊆ (ψ k).target := by
      rintro k m _ ⟨p, ⟨hp, _⟩, rfl⟩
      exact (ψ k).map_source hp
    have hA_disj : ∀ k, Pairwise (AEDisjoint volume on A k) := by
      intro k m n hmn
      change volume (A k m ∩ A k n) = 0
      have hinter : A k m ∩ A k n ⊆ (ψ k) '' ((ψ k).source ∩ (V m ∩ V n)) := by
        rintro w ⟨⟨p, ⟨hpψ, hpVm⟩, rfl⟩, ⟨q, ⟨hqψ, hqVn⟩, hqp⟩⟩
        have heq : p = q := (ψ k).injOn hpψ hqψ hqp.symm
        exact ⟨p, ⟨hpψ, hpVm, heq ▸ hqVn⟩, rfl⟩
      refine measure_mono_null hinter ?_
      rw [OMA.S_mo_324760_Proof.image_inter_eq_transition_image (φ m) (ψ k)
        (inter_subset_left.trans (hV_sub m))]
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((OMA.S_mo_324760_Proof.transition_differentiableOn_real (hφ_atlas m) (hψ_atlas k)).mono
          inter_subset_right) ?_
      exact measure_mono_null inter_subset_left (hV_disj hmn)
    have hA_cover : ∀ k, (⋃ m, A k m) =ᵐ[volume] (ψ k).target := by
      intro k
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : (⋃ m, A k m) ⊆ (ψ k).target := iUnion_subset (hA_sub k)
        rw [sdiff_eq_empty.mpr hsub, measure_empty]
      · have hsub : (ψ k).target \ ⋃ m, A k m ⊆
            ⋃ r : ι, (ψ k ∘ (φ r).symm) ''
              (φ r '' ((φ r).source \ ⋃ n, V n) ∩ ((φ r).symm.trans (ψ k)).source) := by
          intro w ⟨hw_tgt, hw_notU⟩
          set p := (ψ k).symm w
          have hpψ : p ∈ (ψ k).source := (ψ k).map_target hw_tgt
          have hpw : ψ k p = w := (ψ k).right_inv hw_tgt
          have hp_notV : p ∉ ⋃ n, V n := by
            intro hpV
            rcases mem_iUnion.mp hpV with ⟨n, hpVn⟩
            exact hw_notU (mem_iUnion.mpr ⟨n, p, ⟨hpψ, hpVn⟩, hpw⟩)
          have hp_cov : p ∈ ⋃ r, (φ r).source := by rw [hφ_cover]; exact mem_univ p
          rcases mem_iUnion.mp hp_cov with ⟨r, hpφ⟩
          refine mem_iUnion.mpr ⟨r, φ r p, ⟨⟨p, ⟨hpφ, hp_notV⟩, rfl⟩, ?_⟩, ?_⟩
          · refine ⟨(φ r).map_source hpφ, ?_⟩
            simpa [(φ r).left_inv hpφ] using hpψ
          · simp [Function.comp_apply, (φ r).left_inv hpφ, hpw]
        refine measure_mono_null hsub (measure_iUnion_null fun r => ?_)
        refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
          ((OMA.S_mo_324760_Proof.transition_differentiableOn_real (hφ_atlas r) (hψ_atlas k)).mono
            inter_subset_right) ?_
        exact measure_mono_null inter_subset_left (hV_cover r)
    have hGH_eq : ∀ k m z, z ∈ B k m →
        ((‖deriv (ψ k ∘ (φ m).symm) z‖ ^ 2 : ℝ) : ℂ) * G k (ψ k ((φ m).symm z)) = H k m z := by
      intro k m z hz
      have hz_src : z ∈ ((φ m).symm.trans (ψ k)).source := hz.2
      have hpψ : (φ m).symm z ∈ (ψ k).source := hz_src.2
      have htr := η.transform (φ m) (hφ_atlas m) (ψ k) (hψ_atlas k) z hz_src
      dsimp only [G, H]
      rw [(ψ k).left_inv hpψ]
      calc
        ((‖deriv (ψ k ∘ (φ m).symm) z‖ ^ 2 : ℝ) : ℂ) *
            (((ρ k ((φ m).symm z) : ℝ) : ℂ) * η.coeff (ψ k) (ψ k ((φ m).symm z)))
            = ((ρ k ((φ m).symm z) : ℝ) : ℂ) *
                (η.coeff (ψ k) (ψ k ((φ m).symm z)) *
                  ((‖deriv (ψ k ∘ (φ m).symm) z‖ ^ 2 : ℝ) : ℂ)) := by ring
        _ = ((ρ k ((φ m).symm z) : ℝ) : ℂ) * η.coeff (φ m) z := by rw [← htr]
    have hH_zero_diff : ∀ k m z, z ∈ (φ m '' V m) \ ((φ m).symm.trans (ψ k)).source →
        H k m z = 0 := by
      rintro k m _ ⟨⟨p, hpV, rfl⟩, hz_not⟩
      have hpφ : p ∈ (φ m).source := hV_sub m hpV
      have hp_notψ : p ∉ (ψ k).source := by
        intro hpψ
        apply hz_not
        refine ⟨(φ m).map_source hpφ, ?_⟩
        simpa [(φ m).left_inv hpφ] using hpψ
      have hp_notSupp : p ∉ tsupport (ρ k) := fun h => hp_notψ (hρ_sub k h)
      have hρ0 : ρ k p = 0 := (notMem_tsupport_iff_eventuallyEq.mp hp_notSupp).self_of_nhds
      dsimp only [H]
      rw [(φ m).left_inv hpφ, hρ0]
      simp
    have hH_int : ∀ k m, IntegrableOn (H k m) (φ m '' V m) volume := by
      intro k m
      have hB_int : IntegrableOn (H k m) (B k m) volume := by
        have hA_int : IntegrableOn (G k) ((ψ k ∘ (φ m).symm) '' B k m) volume := by
          rw [← hA_eq k m]
          exact (hG_int k).mono_set (hA_sub k m)
        exact OMA.S_mo_324760_Proof.transition_integrableOn_of_image (hφ_atlas m) (hψ_atlas k)
          inter_subset_right (hB_meas k m) hA_int (hGH_eq k m)
      exact OMA.S_mo_324760_Proof.integrableOn_extend_zero_on_diff (hV_meas m)
        ((φ m).symm.trans (ψ k)).open_source hB_int (hH_zero_diff k m)
    have hA_eq_H : ∀ k m, ∫ w in A k m, G k w = ∫ z in φ m '' V m, H k m z := by
      intro k m
      rw [hA_eq k m,
        OMA.S_mo_324760_Proof.transition_integral_image (hφ_atlas m) (hψ_atlas k)
          inter_subset_right (hB_meas k m) (G k) (H k m) (hGH_eq k m)]
      exact OMA.S_mo_324760_Proof.setIntegral_extend_zero_on_diff
        ((φ m).symm.trans (ψ k)).open_source (hH_int k m) (hH_zero_diff k m)
    have hHasSum_k : ∀ k, HasSum (fun m => ∫ z in φ m '' V m, H k m z)
        (∫ w in (ψ k).target, G k w) := by
      intro k
      have hIntU : IntegrableOn (G k) (⋃ m, A k m) volume :=
        (hG_int k).congr_set_ae (hA_cover k)
      have hhs := hasSum_integral_iUnion_ae (hA_meas k) (hA_disj k) hIntU
      rw [setIntegral_congr_set (hA_cover k)] at hhs
      simpa only [hA_eq_H k] using hhs
    have hsum := hasSum_sum fun k (_ : k ∈ K) => hHasSum_k k
    refine hsum.congr_fun fun m => ?_
    rw [← integral_finsetSum K fun k _ => hH_int k m]
    congr 1
    ext z
    dsimp only [H]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hρ_sum_eq_one ((φ m).symm z),
      Complex.ofReal_one, one_mul]
  simpa only [OMA.S_mo_324760.chartIntegral] using hmain.mul_left (-2 * Complex.I)
