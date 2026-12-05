import OMAStatements.S_mo_291216

open OMA.S_mo_291216 MeasureTheory Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

private lemma exponent_ne_zero {p : ℝ≥0} (hp : 1 ≤ p) : p ≠ 0 :=
  (zero_lt_one.trans_le hp).ne'

private lemma measurable_section_norm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {p : ℝ≥0} (hp : p ≠ 0) {f : α × β → ℝ}
    (hf : Measurable f) :
    Measurable (fun t => eLpNorm (fun x => f (t, x)) (p : ℝ≥0∞) ν) := by
  simp only [eLpNorm_nnreal_eq_lintegral hp]
  exact (hf.enorm.pow_const (p : ℝ)).lintegral_prod_right'.pow_const _

private lemma mixed_congr {n : ℕ} {T : ℝ} {p q : ℝ≥0} {f g : SpaceTime n → ℝ}
    (h : f =ᵐ[(timeMeasure T).prod volume] g) :
    mixedNorm T p q f = mixedNorm T p q g := by
  apply eLpNorm_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  exact eLpNorm_congr_ae ht

private lemma mixed_add_le {n : ℕ} {T : ℝ} {p q : ℝ≥0} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f g : SpaceTime n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    mixedNorm T p q (f + g) ≤ mixedNorm T p q f + mixedNorm T p q g := by
  let F := fun t => eLpNorm (fun x => f (t, x)) (p : ℝ≥0∞) volume
  let G := fun t => eLpNorm (fun x => g (t, x)) (p : ℝ≥0∞) volume
  calc
    mixedNorm T p q (f + g) ≤ eLpNorm (F + G) (q : ℝ≥0∞) (timeMeasure T) := by
      apply eLpNorm_mono_enorm
      intro t
      simp only [enorm_eq_self, Pi.add_apply, F, G]
      exact eLpNorm_add_le
        (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (by exact_mod_cast hp)
    _ ≤ mixedNorm T p q f + mixedNorm T p q g :=
      eLpNorm_add_le (measurable_section_norm (exponent_ne_zero hp) hf).aestronglyMeasurable
        (measurable_section_norm (exponent_ne_zero hp) hg).aestronglyMeasurable
        (by exact_mod_cast hq)

private lemma tendsto_section_norm_zero {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [ContinuousENorm E]
    {μ : Measure α} {p : ℝ≥0} (hp : p ≠ 0)
    {u : ℕ → α → E} {b : α → E} (hu : ∀ k, AEMeasurable (u k) μ)
    (hbound : ∀ k, ∀ᵐ x ∂μ, ‖u k x‖ₑ ≤ ‖b x‖ₑ)
    (hb : eLpNorm b (p : ℝ≥0∞) μ < ⊤)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖u k x‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k) (p : ℝ≥0∞) μ) atTop (𝓝 0) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast pos_of_ne_zero hp
  have hint := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by exact_mod_cast hp) ENNReal.coe_ne_top hb
  have h := tendsto_lintegral_of_dominated_convergence'
    (fun x => ‖b x‖ₑ ^ (p : ℝ)) (fun k => (hu k).enorm.pow_const _)
    (fun k => (hbound k).mono fun x hx => ENNReal.rpow_le_rpow hx hp'.le)
    (by simpa using hint.ne)
    (f := fun _ => 0) (hlim.mono fun _ hx => by
      simpa [ENNReal.zero_rpow_of_pos hp'] using hx.ennrpow_const (p : ℝ))
  simp only [lintegral_zero] at h
  simpa only [eLpNorm_nnreal_eq_lintegral hp, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp')]
    using h.ennrpow_const (1 / (p : ℝ))

-- Apply dominated convergence in space, then in time.
private lemma tendsto_mixed_zero {n : ℕ} {T : ℝ} {p q : ℝ≥0}
    (hp : p ≠ 0) (hq : q ≠ 0) {u : ℕ → SpaceTime n → ℝ} {b : SpaceTime n → ℝ}
    (hu : ∀ k, Measurable (u k)) (hb : Measurable b)
    (hbound : ∀ k z, ‖u k z‖ ≤ ‖b z‖) (hfinite : mixedNorm T p q b < ⊤)
    (hlim : ∀ᵐ z ∂(timeMeasure T).prod volume, ∀ᶠ k in atTop, u k z = 0) :
    Tendsto (fun k => mixedNorm T p q (u k)) atTop (𝓝 0) := by
  refine tendsto_section_norm_zero hq
    (fun k => (measurable_section_norm (ν := volume) hp (hu k)).aemeasurable) ?_ hfinite ?_
  · intro k
    exact ae_of_all _ fun t => eLpNorm_mono fun x => hbound k (t, x)
  · have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by exact_mod_cast hq) ENNReal.coe_ne_top hfinite
    have hlt := ae_lt_top (μ := timeMeasure T) ((measurable_section_norm (ν := volume) hp hb).pow_const
      ((q : ℝ≥0∞).toReal)) hfin.ne
    have hq' : 0 < (q : ℝ) := by exact_mod_cast pos_of_ne_zero hq
    filter_upwards [hlt, Measure.ae_ae_of_ae_prod hlim] with t ht htz
    have ht' : eLpNorm (fun x => b (t, x)) (p : ℝ≥0∞) volume < ⊤ := by
      by_contra! h
      simp [top_unique h, ENNReal.top_rpow_of_pos hq'] at ht
    refine tendsto_section_norm_zero hp (u := fun k x => u k (t, x))
      (fun k => ((hu k).comp (measurable_const.prodMk measurable_id)).aemeasurable) ?_ ht' ?_
    · exact fun k => ae_of_all _ fun x => by
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hbound k (t, x))
    · filter_upwards [htz] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with k hk
      simp [hk]

private lemma section_norm_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {r : ℝ≥0} (hr : r ≠ 0) {f : α × β → ℝ} (hf : Measurable f) :
    eLpNorm (fun t => eLpNorm (fun x => f (t, x)) (r : ℝ≥0∞) ν) (r : ℝ≥0∞) μ =
      eLpNorm f (r : ℝ≥0∞) (μ.prod ν) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  simp_rw [eLpNorm_nnreal_eq_lintegral hr, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hr', ENNReal.rpow_one]
  rw [lintegral_prod _ (hf.enorm.pow_const (r : ℝ)).aemeasurable]

-- On bounded spatial support, a single product exponent controls both seminorms.
private lemma mixed_le_product_norm {n : ℕ} (T : ℝ) {p q r : ℝ≥0}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p ≤ r) (hqr : q ≤ r)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : SpaceTime n → ℝ,
      Measurable f → (∀ z, z.2 ∉ s → f z = 0) →
      mixedNorm T p q f ≤ eLpNorm f (r : ℝ≥0∞) volume * C := by
  let μ := timeMeasure T
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict s
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hs.measure_lt_top (μ := volume)⟩
  have hμ : μ univ < ⊤ := by
    change (volume.restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt
      (isCompact_Icc.measure_lt_top (μ := volume))
  have hν : ν univ < ⊤ := measure_lt_top _ _
  have hp' : 0 < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans_le hq
  have hpr' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpr
  have hqr' : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  let A := ν univ ^ (1 / (p : ℝ) - 1 / (r : ℝ))
  let B := μ univ ^ (1 / (q : ℝ) - 1 / (r : ℝ))
  have hA : A < ⊤ := ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hp' hpr')) hν.ne
  have hB : B < ⊤ := ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hq' hqr')) hμ.ne
  refine ⟨B * A, (ENNReal.mul_lt_top hB hA).ne, fun f hf hfs => ?_⟩
  let F := fun t => eLpNorm (fun x => f (t, x)) (p : ℝ≥0∞) ν
  let G := fun t => eLpNorm (fun x => f (t, x)) (r : ℝ≥0∞) ν
  have hG : Measurable G := measurable_section_norm (exponent_ne_zero (hp.trans hpr)) hf
  have hFG : eLpNorm F (q : ℝ≥0∞) μ ≤ A * eLpNorm G (q : ℝ≥0∞) μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (q : ℝ≥0∞) hG.aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    simp only [enorm_eq_self, F, G, mul_comm A]
    simpa [A, Function.comp_def] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν)
      (show (p : ℝ≥0∞) ≤ (r : ℝ≥0∞) by exact_mod_cast hpr)
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hGr : eLpNorm G (q : ℝ≥0∞) μ ≤ eLpNorm G (r : ℝ≥0∞) μ * B := by
    simpa [B] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (show (q : ℝ≥0∞) ≤ (r : ℝ≥0∞) by exact_mod_cast hqr) hG.aestronglyMeasurable
  have hnorm : mixedNorm T p q f = eLpNorm F (q : ℝ≥0∞) μ := by
    apply eLpNorm_congr_ae
    refine ae_of_all _ fun t => ?_
    exact (eLpNorm_restrict_eq_of_support_subset (fun x hx => by
      by_contra hxs
      exact hx (hfs (t, x) hxs))).symm
  rw [hnorm]
  calc
    eLpNorm F (q : ℝ≥0∞) μ ≤ A * eLpNorm G (q : ℝ≥0∞) μ := hFG
    _ ≤ A * (eLpNorm G (r : ℝ≥0∞) μ * B) := mul_le_mul_right hGr _
    _ = eLpNorm f (r : ℝ≥0∞) (μ.prod ν) * (B * A) := by
      rw [section_norm_product (exponent_ne_zero (hp.trans hpr)) hf]
      ac_rfl
    _ ≤ eLpNorm f (r : ℝ≥0∞) volume * (B * A) := by
      gcongr
      have hprod : μ.prod ν = (volume : Measure (SpaceTime n)).restrict (Ioo 0 T ×ˢ s) :=
        Measure.prod_restrict _ _
      rw [hprod]
      exact Measure.restrict_le_self

private lemma exists_cutoff {n : ℕ} {K L : Set (SpaceTime n)}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) :
    ∃ χ : SpaceTime n → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ L ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ K, χ z = 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, by simp, by simp, by simp⟩
  obtain ⟨φ, hs, hφ, hrange⟩ :=
    (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hφ.continuous.continuousOn
  have hzpos : 0 < φ z :=
    lt_of_le_of_ne (hrange (mem_range_self z)).1 (by
      have hzs : z ∈ support φ := hs.symm ▸ hKL hz
      exact (mem_support.mp hzs).symm)
  let χ := fun w => Real.smoothTransition (φ w / φ z)
  refine ⟨χ, Real.smoothTransition.contDiff.comp (hφ.div_const _), ?_,
    fun w => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  · apply hL.isClosed.closure_subset_iff.mpr
    intro w hw
    by_contra hwL
    have hwφ : w ∉ support φ := hs ▸ fun hw' => hwL (interior_subset hw')
    exact hw (by simp [χ, notMem_support.mp hwφ])
  · intro w hw
    exact Real.smoothTransition.one_of_one_le ((one_le_div hzpos).mpr (hmin hw))

private lemma approximate_on_compact {n : ℕ} {T : ℝ} {p q : ℝ≥0}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {K L : Set (SpaceTime n)}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) (hLstrip : L ⊆ strip n T)
    {f : SpaceTime n → ℝ} (hf : Measurable f) (hfs : support f ⊆ K)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ g : SpaceTime n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ strip n T ∧ mixedNorm T p q g < ⊤ ∧
      mixedNorm T p q (f - g) < ENNReal.ofReal η := by
  let r := max p q
  have hpr : p ≤ r := le_max_left _ _
  have hqr : q ≤ r := le_max_right _ _
  have hr : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hp.trans hpr
  have hfcompact : HasCompactSupport f :=
    hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hfs)
  have hfLp : MemLp f (r : ℝ≥0∞) volume :=
    hfcompact.memLp_of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  obtain ⟨C, hC, hcomp⟩ :=
    mixed_le_product_norm T hp hq hpr hqr (hL.image continuous_snd)
  obtain ⟨δ, hδ, hδη⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt hC (ENNReal.ofReal_pos.mpr hη).ne'
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨a, _, ha, herr⟩ := hfLp.exist_eLpNorm_sub_le ENNReal.coe_ne_top hr hδ'
  obtain ⟨χ, hχ, hχL, hχrange, hχK⟩ := exists_cutoff hK hL hKL
  -- The cutoff fixes f and only decreases the error in the product norm.
  let g := χ * a
  have hg : ContDiff ℝ ∞ g := hχ.mul ha
  have hgL : tsupport g ⊆ L := tsupport_mul_subset_left.trans hχL
  have hgcompact : HasCompactSupport g := hL.of_isClosed_subset isClosed_closure hgL
  have hgs : ∀ z, z.2 ∉ Prod.snd '' L → g z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz ⟨z, hgL hz', rfl⟩)
  have hLp : eLpNorm (f - g) (r : ℝ≥0∞) volume ≤ (δ : ℝ≥0∞) := by
    have herr' : eLpNorm (f - a) (r : ℝ≥0∞) volume ≤ (δ : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using herr
    refine (eLpNorm_mono (f := f - g) fun z => ?_).trans herr'
    have hfix : χ z * f z = f z := by
      by_cases hz : z ∈ K
      · rw [hχK z hz, one_mul]
      · have hfz := notMem_support.mp (fun hz' => hz (hfs hz'))
        rw [hfz, mul_zero]
    change ‖f z - χ z * a z‖ ≤ ‖f z - a z‖
    rw [show f z - χ z * a z = χ z * (f z - a z) by rw [mul_sub, hfix], norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (hχrange z).1]
      exact (hχrange z).2)
  refine ⟨g, hg, hgcompact, hgL.trans hLstrip, ?_, ?_⟩
  · exact (hcomp g hg.continuous.measurable hgs).trans_lt
      (ENNReal.mul_lt_top (hg.continuous.memLp_of_hasCompactSupport hgcompact).2 hC.lt_top)
  · apply lt_of_le_of_lt (hcomp (f - g) (hf.sub hg.continuous.measurable) ?_)
      ((mul_le_mul_left hLp C).trans_lt hδη)
    intro z hz
    have hfz : f z = 0 := notMem_support.mp (fun hz' =>
      hz ⟨z, interior_subset (hKL (hfs hz')), rfl⟩)
    simp [hfz, hgs z hz]

theorem OMA.solution : type_of% @OMA.S_mo_291216.main := by
  classical
  intro n T p q hp hq f hf hfinite ε hε
  let F := hf.mk f
  have hF : Measurable F := hf.measurable_mk
  have hfF : f =ᵐ[(timeMeasure T).prod volume] F := hf.ae_eq_mk
  have hFfinite : mixedNorm T p q F < ⊤ := (mixed_congr (p := p) (q := q) hfF) ▸ hfinite
  have hstrip : IsOpen (strip n T) := isOpen_Ioo.prod isOpen_univ
  have : LocallyCompactSpace (strip n T) := hstrip.locallyCompactSpace
  let E := CompactExhaustion.choice (strip n T)
  let K : ℕ → Set (SpaceTime n) := fun k => Subtype.val '' E k
  have hK : ∀ k, IsCompact (K k) := fun k => (E.isCompact k).image continuous_subtype_val
  have hKstrip : ∀ k, K k ⊆ strip n T := by
    rintro k _ ⟨z, _, rfl⟩
    exact z.property
  let A : ℕ → Set (SpaceTime n) := fun k => K k ∩ {z | ‖F z‖ ≤ (k : ℝ)}
  let u : ℕ → SpaceTime n → ℝ := fun k => (A k).indicator F
  have hu : ∀ k, Measurable (u k) := fun k =>
    hF.indicator ((hK k).isClosed.measurableSet.inter (measurableSet_le hF.norm measurable_const))
  have htrunc : Tendsto (fun k => mixedNorm T p q (F - u k)) atTop (𝓝 0) := by
    refine tendsto_mixed_zero (exponent_ne_zero hp) (exponent_ne_zero hq)
      (fun k => hF.sub (hu k)) hF ?_ hFfinite ?_
    · intro k z
      by_cases hz : z ∈ A k <;> simp [u, hz]
    · have hae : ∀ᵐ z ∂(timeMeasure T).prod volume, z ∈ strip n T := by
        rw [show (timeMeasure T).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) =
          (volume : Measure (SpaceTime n)).restrict (strip n T) by
            change (volume.restrict (Ioo 0 T)).prod volume =
              ((volume : Measure ℝ).prod
                (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict (Ioo 0 T ×ˢ univ)
            rw [← Measure.prod_restrict, Measure.restrict_univ]]
        exact ae_restrict_mem hstrip.measurableSet
      filter_upwards [hae] with z hz
      obtain ⟨j, hj⟩ := E.exists_mem ⟨z, hz⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖F z‖
      filter_upwards [eventually_ge_atTop (max j m)] with k hk
      have hzA : z ∈ A k := ⟨⟨⟨z, hz⟩, E.subset ((le_max_left j m).trans hk) hj, rfl⟩,
        hm.trans (by exact_mod_cast (le_max_right j m).trans hk)⟩
      simp [u, hzA]
  have hhalf : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨k, hk⟩ := (htrunc.eventually_lt_const hhalf).exists
  obtain ⟨L, hL, hKL, hLstrip⟩ := exists_compact_between (hK k) hstrip (hKstrip k)
  have huk : support (u k) ⊆ K k := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun hzA : z ∈ A k => h hzA.1) _)
  have hub : ∀ z, ‖u k z‖ ≤ (k : ℝ) := by
    intro z
    by_cases hz : z ∈ A k
    · rw [show u k z = F z from indicator_of_mem hz _]
      exact hz.2
    · simp [u, hz]
  obtain ⟨g, hg, hgc, hgs, hgn, herror⟩ :=
    approximate_on_compact hp hq (hK k) hL hKL hLstrip (hu k) huk k hub (half_pos hε)
  have hFg : mixedNorm T p q (F - g) < ENNReal.ofReal ε := by
    rw [show F - g = (F - u k) + (u k - g) by abel]
    refine (mixed_add_le hp hq (hF.sub (hu k)) ((hu k).sub hg.continuous.measurable)).trans_lt ?_
    calc
      mixedNorm T p q (F - u k) + mixedNorm T p q (u k - g)
          < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hk herror
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
        add_halves]
  have hfg : mixedNorm T p q (f - g) < ENNReal.ofReal ε := by
    rw [mixed_congr (hfF.sub (EventuallyEq.rfl))]
    exact hFg
  exact ⟨⟨g, hg.continuous.continuousOn, hgn, hfg⟩, ⟨g, hg, hgc, hgs, hgn, hfg⟩⟩
