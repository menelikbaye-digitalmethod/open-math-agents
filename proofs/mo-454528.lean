import OMAStatements.S_mo_454528

namespace ZetaShadows

open Set MeasureTheory Filter ProbabilityTheory OMA.S_mo_454528
open scoped ENNReal Topology

abbrev L : Set ℝ := {x | Liouville x}

lemma measurable_L : MeasurableSet L := IsGδ.setOfPred_liouville.measurableSet

lemma interval_L_uncountable (a b : ℝ) (hab : a < b) :
    ¬ Countable ↥(Ioo a b ∩ L) := by
  intro hc
  let T := Ioo a b ∩ L
  have hT : T.Countable := hc
  have he : Tᶜ = ⋂ x ∈ T, ({x}ᶜ : Set ℝ) := by
    ext x
    simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
    exact ⟨fun hx y hy hxy => hx (hxy.symm ▸ hy), fun h hx => h x hx rfl⟩
  have hr : Tᶜ ∈ residual ℝ := by
    rw [he]
    exact (countable_bInter_mem hT).mpr fun x _ =>
      residual_of_dense_Gδ isOpen_compl_singleton.isGδ (dense_compl_singleton x)
  have hd : Dense (L ∩ Tᶜ) :=
    dense_of_mem_residual (inter_mem eventually_residual_liouville hr)
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact hx'.2 ⟨hx, hx'.1⟩

lemma unit_volume : IsProbabilityMeasure ((volume : Measure ℝ).restrict unitOpen) := by
  constructor
  rw [Measure.restrict_apply_univ, unitOpen, Real.volume_Ioo]
  norm_num

lemma interval_measure (a b : ℝ) (hab : a < b) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ x, ν {x} = 0) ∧ ν (Ioo a b ∩ L)ᶜ = 0 := by
  let T := Ioo a b ∩ L
  have hm : MeasurableSet T := measurableSet_Ioo.inter measurable_L
  letI : StandardBorelSpace T := hm.standardBorel
  let e : ℝ ≃ᵐ T := PolishSpace.measurableEquivOfNotCountable not_countable
    (interval_L_uncountable a b hab)
  let g : ℝ → ℝ := Subtype.val ∘ e
  have hg : Measurable g := measurable_subtype_coe.comp e.measurable
  have hgi : Function.Injective g := Subtype.val_injective.comp e.injective
  let ν := (volume : Measure ℝ).restrict unitOpen
  haveI : IsProbabilityMeasure ν := unit_volume
  refine ⟨ν.map g, Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_⟩
  · intro x
    rw [Measure.map_apply hg (measurableSet_singleton x)]
    apply Set.Subsingleton.measure_zero
    intro u hu v hv
    apply hgi
    exact (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm
  · rw [Measure.map_apply hg hm.compl]
    have he : g ⁻¹' Tᶜ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hx (e x).property
    rw [he, measure_empty]

abbrev RationalInterval := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

lemma singular_full_support :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ x, μ {x} = 0) ∧ μ (unitOpen ∩ L)ᶜ = 0 ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b)) := by
  haveI : Nonempty RationalInterval := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat RationalInterval
  let J (n : ℕ) : Set ℝ := Ioo ((q n).1.1 : ℝ) ((q n).1.2 : ℝ)
  choose ν hprob hsing hsupport using fun n =>
    interval_measure ((q n).1.1 : ℝ) ((q n).1.2 : ℝ) (by exact_mod_cast (q n).2.2.1)
  let w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  let μ := Measure.sum (fun n => w n • ν n)
  have hμ (s : Set ℝ) (hs : MeasurableSet s) :
      μ s = ∑' n, w n * ν n s := by
    rw [Measure.sum_apply _ hs]
    simp [Measure.smul_apply, smul_eq_mul]
  have hJ (n : ℕ) : J n ⊆ unitOpen := by
    intro x hx
    have h0 : (0 : ℝ) ≤ (q n).1.1 := by exact_mod_cast (q n).2.1
    have h1 : ((q n).1.2 : ℝ) ≤ 1 := by exact_mod_cast (q n).2.2.2
    exact ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩
  refine ⟨μ, ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [hμ _ MeasurableSet.univ]
    simp only [fun n => (hprob n).measure_univ, mul_one, w]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · intro x
    rw [hμ _ (measurableSet_singleton x)]
    simp [hsing]
  · have hm : MeasurableSet (unitOpen ∩ L) := measurableSet_Ioo.inter measurable_L
    rw [hμ _ hm.compl]
    have hz (n : ℕ) : ν n (unitOpen ∩ L)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (inter_subset_inter_left _ (hJ n))) (hsupport n)
    simp [hz]
  · intro a b ha hab hb
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨r, hpr, hrb⟩ := exists_rat_btwn hpb
    let j : RationalInterval := ⟨(p, r), by
      constructor
      · exact_mod_cast ha.trans hap.le
      · constructor
        · exact_mod_cast hpr
        · exact_mod_cast hrb.le.trans hb⟩
    obtain ⟨n, hn⟩ := hq j
    have hsub : J n ⊆ Ioo a b := by
      intro x hx
      change x ∈ Ioo ((q n).1.1 : ℝ) ((q n).1.2 : ℝ) at hx
      rw [hn] at hx
      exact ⟨hap.trans hx.1, hx.2.trans hrb⟩
    have hz : ν n (Ioo a b)ᶜ = 0 :=
      measure_mono_null
        (compl_subset_compl.mpr ((inter_subset_left : J n ∩ L ⊆ J n).trans hsub))
        (hsupport n)
    haveI : IsProbabilityMeasure (ν n) := hprob n
    have hm : ν n (Ioo a b) = 1 := by
      simpa using (measure_inter_conull (s := univ) hz)
    rw [hμ _ measurableSet_Ioo]
    have hw : 0 < w n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
    exact lt_of_lt_of_le (by simpa only [hm, mul_one] using hw) (ENNReal.le_tsum n)

lemma image_nonnull_shadows (f : ℝ → ℝ) (hf : Continuous f)
    (hstrict : StrictMonoOn f (Icc 0 1)) :
    HasShadows {p : ℝ × ℝ | p.1 ∈ unitOpen ∧ p.2 = f p.1} := by
  intro a b r _ C hC
  obtain ⟨⟨x, y⟩, ⟨hx, hxy⟩, hCxy⟩ := hC
  change y = f x at hxy
  subst y
  let O := (unitOpen ∩ Ioo a (a + r)) ∩ f ⁻¹' Ioo b (b + r)
  have ho : IsOpen O := (isOpen_Ioo.inter isOpen_Ioo).inter (isOpen_Ioo.preimage hf)
  have hxo : x ∈ O := ⟨⟨hx, hCxy.1⟩, hCxy.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hxo
  let u := x - ε / 2
  let v := x + ε / 2
  have huv : u < v := by dsimp [u, v]; linarith
  have hsub : Icc u v ⊆ O := by
    intro t ht
    apply hball
    rw [Real.ball_eq_Ioo]
    have h1 := ht.1
    have h2 := ht.2
    dsimp [u, v] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hg (z : ℝ) (hz : z ∈ Ioo u v) :
      (z, f z) ∈ {p : ℝ × ℝ | p.1 ∈ unitOpen ∧ p.2 = f p.1} ∩ C := by
    have ht := hsub (Ioo_subset_Icc_self hz)
    exact ⟨⟨ht.1.1, rfl⟩, ht.1.2, ht.2⟩
  have hi : Icc u v ⊆ Icc (0 : ℝ) 1 :=
    fun z hz => Ioo_subset_Icc_self (hsub hz).1.1
  constructor
  · have hpos : 0 < volume (Ioo u v) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    exact hpos.trans_le (measure_mono fun z hz => ⟨(z, f z), hg z hz, rfl⟩)
  · have hpos : 0 < volume (Ioo (f u) (f v)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr
        (hstrict (hi ⟨le_rfl, huv.le⟩) (hi ⟨huv.le, le_rfl⟩) huv))
    refine hpos.trans_le (measure_mono ?_)
    rw [← hf.continuousOn.image_Ioo_of_strictMonoOn huv.le (hstrict.mono hi)]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, f z), hg z hz, rfl⟩

end ZetaShadows

open Set MeasureTheory Filter ProbabilityTheory ZetaShadows OMA.S_mo_454528
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_454528.main := by
  obtain ⟨μ, hprob, hsingle, hsupp, hpos⟩ := singular_full_support
  haveI : IsProbabilityMeasure μ := hprob
  let f := cdf μ
  have hfmeasure : f.measure = μ := measure_cdf μ
  have hnullI : μ unitOpenᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr inter_subset_left) hsupp
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [f.mono.continuousAt_iff_leftLim_eq_rightLim, f.rightLim_eq]
    have h := f.measure_singleton x
    rw [hfmeasure, hsingle] at h
    have h₁ := ENNReal.ofReal_eq_zero.mp h.symm
    have h₂ := f.mono.leftLim_le (x := x) (y := x) le_rfl
    linarith
  have hf0 : f 0 = 0 := by
    change cdf μ 0 = 0
    have hz : μ (Iic 0) = 0 := by
      apply measure_mono_null _ hnullI
      intro x hx hxI
      exact (not_lt_of_ge hx) hxI.1
    rw [cdf_eq_real, measureReal_def, hz, ENNReal.toReal_zero]
  have hf1 : f 1 = 1 := by
    have hz : μ (Iic 1)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (fun x hx => hx.2.le)) hnullI
    have he : μ (Iic 1) = 1 := by simpa using measure_inter_conull (s := univ) hz
    change cdf μ 1 = 1
    rw [cdf_eq_real, measureReal_def, he, ENNReal.toReal_one]
  have hstrict : StrictMonoOn f (Icc 0 1) := by
    intro x hx y hy hxy
    have hp : 0 < μ (Ioc x y) :=
      (hpos x y hx.1 hxy hy.2).trans_le (measure_mono Ioo_subset_Ioc_self)
    rw [← hfmeasure, f.measure_Ioc] at hp
    exact sub_pos.mp (ENNReal.ofReal_pos.mp hp)
  have himage : f '' unitOpen = unitOpen := by
    rw [unitOpen, hf.continuousOn.image_Ioo_of_strictMonoOn zero_le_one hstrict, hf0, hf1]
  have hInto : MapsTo f unitOpen unitOpen := fun x hx => himage.subset ⟨x, hx, rfl⟩
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict unitOpen) := unit_volume
  have hmap : μ.map f = (volume : Measure ℝ).restrict unitOpen := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply hf.measurable measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic,
      ← measure_inter_conull (s := f ⁻¹' Iic y) hnullI]
    by_cases hy0 : y ≤ 0
    · have h₁ : f ⁻¹' Iic y ∩ unitOpen = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (not_lt_of_ge (hx.1.trans hy0)) (hInto hx.2).1
      have h₂ : Iic y ∩ unitOpen = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (not_lt_of_ge (hx.1.trans hy0)) hx.2.1
      rw [h₁, h₂, measure_empty, measure_empty]
    · by_cases hy1 : 1 ≤ y
      · have h₁ : f ⁻¹' Iic y ∩ unitOpen = unitOpen :=
          inter_eq_right.mpr fun x hx => (hInto hx).2.le.trans hy1
        have h₂ : Iic y ∩ unitOpen = unitOpen :=
          inter_eq_right.mpr fun x hx => hx.2.le.trans hy1
        have hm : μ unitOpen = 1 := by
          simpa using measure_inter_conull (s := univ) hnullI
        rw [h₁, h₂, hm, unitOpen, Real.volume_Ioo]
        norm_num
      · have hy : y ∈ unitOpen := ⟨lt_of_not_ge hy0, lt_of_not_ge hy1⟩
        have hmem : y ∈ f '' unitOpen := himage.symm.subset hy
        obtain ⟨x, hx, rfl⟩ := hmem
        have h₁ : f ⁻¹' Iic (f x) ∩ unitOpen = Iic x ∩ unitOpen := by
          ext z
          constructor
          · rintro ⟨hz, hzI⟩
            exact ⟨(hstrict.le_iff_le (Ioo_subset_Icc_self hzI) (Ioo_subset_Icc_self hx)).1 hz, hzI⟩
          · rintro ⟨hz, hzI⟩
            exact ⟨f.mono hz, hzI⟩
        have h₂ : Iic (f x) ∩ unitOpen = Ioc 0 (f x) := by
          ext z
          constructor
          · exact fun hz => ⟨hz.2.1, hz.1⟩
          · exact fun hz => ⟨hz.2, hz.1, hz.2.trans_lt (hInto hx).2⟩
        rw [h₁, h₂, measure_inter_conull hnullI, Real.volume_Ioc, sub_zero]
        exact (ofReal_cdf μ x).symm
  let W := unitOpen \ L
  have hWm : MeasurableSet W := measurableSet_Ioo.diff measurable_L
  have hW1 : volume W = 1 := by
    have hv : volume L = 0 := volume_setOfPred_liouville
    have hn : volume (Lᶜ)ᶜ = 0 := by simpa using hv
    rw [show W = unitOpen ∩ Lᶜ by rfl, measure_inter_conull hn,
      unitOpen, Real.volume_Ioo]
    norm_num
  have hW0 : μ W = 0 := by
    apply measure_mono_null _ hsupp
    intro x hx h
    exact hx.2 h.2
  have hiW : f '' W ⊆ unitOpen := by
    rintro _ ⟨x, hx, rfl⟩
    exact hInto hx.1
  have hmW : MeasurableSet (f '' W) :=
    hWm.image_of_continuousOn_injOn hf.continuousOn
      (hstrict.injOn.mono fun _ hx => Ioo_subset_Icc_self hx.1)
  have hpW : f ⁻¹' (f '' W) ∩ unitOpen = W := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hx⟩
      have he := hstrict.injOn (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hx) hzx
      rwa [← he]
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hx.1⟩
  have hvol : volume (f '' W) = 0 := by
    have he := congrArg (fun ν : Measure ℝ => ν (f '' W)) hmap
    rw [Measure.map_apply hf.measurable hmW, Measure.restrict_apply hmW,
      inter_eq_left.mpr hiW, ← measure_inter_conull (s := f ⁻¹' (f '' W)) hnullI, hpW, hW0] at he
    exact he.symm
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ unitOpen ∧ p.2 = f p.1}
  refine ⟨S, ⟨(1/2, f (1/2)), by exact ⟨by norm_num [unitOpen], rfl⟩⟩,
    ?_, ?_, image_nonnull_shadows f hf hstrict, W, sdiff_subset, hW1, ?_⟩
  · rintro ⟨x, y⟩ h
    change x ∈ unitOpen ∧ y = f x at h
    rcases h with ⟨hx, rfl⟩
    exact ⟨hx, hInto hx⟩
  · have hc : IsClosed {p : ↥(unitOpen ×ˢ unitOpen) | p.1.2 = f p.1.1} :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val)
        (hf.comp (continuous_fst.comp continuous_subtype_val))
    convert hc using 1
    ext p
    exact ⟨fun hp => hp.2, fun hp => ⟨p.property.1, hp⟩⟩
  · have he : neighbors S W = f '' W := by
      ext y
      constructor
      · rintro ⟨x, hx, _, hxy⟩
        exact ⟨x, hx, hxy.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hx.1, rfl⟩
    rw [he, hvol]
