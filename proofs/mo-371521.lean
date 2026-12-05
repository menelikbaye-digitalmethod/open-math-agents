import OMAStatements.S_mo_371521

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace CadlagAux

open OMA.S_mo_371521

lemma leftLim_tendsto_within_open {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {f : α → ℝ} {s : Set α} {x : α} {y : ℝ}
    (hs : IsOpen s) (hf : Tendsto f (𝓝[s] x) (𝓝 y)) :
    Tendsto f.leftLim (𝓝[s] x) (𝓝 y) := by
  apply (closed_nhds_basis y).tendsto_right_iff.2
  rintro K ⟨hK, hclosed⟩
  obtain ⟨A, hA, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf hK)
  obtain ⟨B, hBA, hBo, hBx⟩ := mem_nhds_iff.mp hA
  have hevent : ∀ᶠ z in 𝓝[s] x, z ∈ B ∩ s :=
    inter_mem (nhdsWithin_le_nhds (hBo.mem_nhds hBx)) self_mem_nhdsWithin
  filter_upwards [hevent] with t ht
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim f t)
  have hB : B ∩ s ∈ 𝓝[≤] t := nhdsWithin_le_nhds ((hBo.inter hs).mem_nhds ht)
  filter_upwards [hB] with z hz
  exact hsub ⟨hBA hz.1, hz.2⟩

lemma jump_small {T : ℝ} (f : Path T) (x : Time T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] x, dist (f.val.leftLim t) (f.val t) < ε := by
  have hl := tendsto_leftLim_of_tendsto (f.property.2 x)
  have hr : Tendsto f.val (𝓝[>] x) (𝓝 (f.val x)) :=
    (f.property.1 x).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have h := (leftLim_tendsto_within_open isOpen_Iio hl).dist hl
    rw [dist_self] at h
    exact h (Iio_mem_nhds hε)
  · have h := (leftLim_tendsto_within_open isOpen_Ioi hr).dist hr
    rw [dist_self] at h
    exact h (Iio_mem_nhds hε)

lemma finite_jumps {T : ℝ} (f : Path T) {ε : ℝ} (hε : 0 < ε) :
    {t : Time T | ε ≤ dist (f.val.leftLim t) (f.val t)}.Finite := by
  by_contra h
  let : CompactSpace (Time T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_univ
    (subset_univ _)
  exact ((accPt_iff_frequently_nhdsNE.mp hx).and_eventually (jump_small f x hε))
    (.of_forall fun _ ⟨hge, hlt⟩ => (not_lt_of_ge hge) hlt)

lemma measurable_eval {T : ℝ} (t : Time T) : Measurable (fun f : Path T => f.val t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_left {T : ℝ} (t : Time T) :
    Measurable (fun f : Path T => f.val.leftLim t) := by
  rcases eq_or_neBot (𝓝[<] t) with hb | hb
  · simpa only [leftLim_eq_of_eq_bot _ hb] using measurable_eval t
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
  refine measurable_of_tendsto_metrizable (fun n => measurable_eval (u n)) ?_
  exact tendsto_pi_nhds.mpr fun f =>
    (tendsto_leftLim_of_tendsto (f.property.2 t)).comp hu

def jumps {T : ℝ} (ε : ℝ) (t : Time T) : Set (Path T) :=
  {f | ε ≤ dist (f.val.leftLim t) (f.val t)}

lemma measurable_jumps {T : ℝ} (ε : ℝ) (t : Time T) :
    MeasurableSet (jumps ε t) :=
  measurableSet_le measurable_const ((measurable_left t).dist (measurable_eval t))

lemma finite_large_probability {T : ℝ} (μ : Measure (Path T)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 0 < p) :
    {t | p ≤ μ (jumps ε t)}.Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  let U (n : ℕ) : Set (Path T) := ⋃ m ≥ n, jumps ε (e m).val
  have hU : ∀ n, MeasurableSet (U n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurable_jumps ε (e m).val
  have hanti : Antitone U := by
    intro n k hnk f hf
    obtain ⟨m, hm⟩ := mem_iUnion.mp hf
    obtain ⟨hk, hmem⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hnk.trans hk, hmem⟩⟩
  have h_empty : (⋂ n, U n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hfin : {m : ℕ | f ∈ jumps ε (e m).val}.Finite := by
      change ((Subtype.val ∘ e) ⁻¹' {t : Time T | ε ≤ dist (f.val.leftLim t) (f.val t)}).Finite
      exact (finite_jumps f hε).preimage (Subtype.val_injective.comp e.injective).injOn
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hf (N + 1))
    obtain ⟨hmN, hmem⟩ := mem_iUnion.mp hm
    have : m ≤ N := hN hmem
    omega
  have hmeasure := hanti.measure_iInter (μ := μ) (fun n => (hU n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [h_empty, measure_empty] at hmeasure
  have h_lower : p ≤ ⨅ n, μ (U n) := by
    refine le_iInf fun n => (e n).property.trans (measure_mono ?_)
    intro f hf
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hf⟩⟩
  exact (not_le_of_gt hp) (hmeasure ▸ h_lower)

lemma countable_bad {T : ℝ} (μ : Measure (Path T)) [IsProbabilityMeasure μ] :
    {t : Time T | μ {f : Path T | f.val.leftLim t = f.val t} ≠ 1}.Countable := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  apply Set.Countable.mono (s₂ := ⋃ n, ⋃ k, {t | ENNReal.ofReal (r k) ≤ μ (jumps (r n) t)})
  · intro t ht
    by_contra h
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at h
    have hz (n : ℕ) : μ (jumps (r n) t) = 0 := by
      by_contra hn
      let a := μ (jumps (r n) t)
      have hapos : 0 < a.toReal := ENNReal.toReal_pos hn (measure_ne_top _ _)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hapos
      have hk' : ENNReal.ofReal (r k) ≤ a := by
        rw [← ENNReal.ofReal_toReal (show a ≠ ∞ from measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hk.le
      exact h n k hk'
    have hcompl : {f : Path T | f.val.leftLim t = f.val t}ᶜ = ⋃ n, jumps (r n) t := by
      ext f
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, jumps]
      constructor
      · intro he
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact dist_pos.mp ((hr n).trans_le hn)
    have hzero : μ (⋃ n, jumps (r n) t) = 0 := measure_iUnion_null hz
    have hm : MeasurableSet (⋃ n, jumps (r n) t) :=
      MeasurableSet.iUnion fun n => measurable_jumps (r n) t
    apply ht
    have h := measure_compl hm (measure_ne_top μ _)
    rw [hzero, tsub_zero, measure_univ, ← hcompl, compl_compl] at h
    exact h
  · exact Set.countable_iUnion fun n => Set.countable_iUnion fun k =>
      (finite_large_probability μ (hr n) (ENNReal.ofReal_pos.mpr (hr k))).countable

end CadlagAux

open OMA.S_mo_371521 CadlagAux

theorem OMA.solution : type_of% @OMA.S_mo_371521.main := by
  intro T μ hμ
  let good : Set (Time T) := {t | μ {f : Path T | f.val.leftLim t = f.val t} = 1}
  change Dense good
  by_cases hT : 0 < T
  · let bad : Set ℝ := Subtype.val '' goodᶜ
    have hd : Dense badᶜ := Set.Countable.dense_compl (𝕜 := ℝ)
      ((countable_bad μ).image Subtype.val)
    have hsub : Ioo 0 T ∩ badᶜ ⊆ Subtype.val '' good := by
      rintro x ⟨hx, hxb⟩
      refine ⟨⟨x, ⟨hx.1.le, hx.2.le⟩⟩, ?_, rfl⟩
      by_contra h
      exact hxb ⟨_, h, rfl⟩
    have hclosure : Ioo 0 T ⊆ closure (Subtype.val '' good) :=
      (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_mono hsub)
    have hInterval : Icc 0 T ⊆ closure (Subtype.val '' good) := by
      rw [← closure_Ioo hT.ne]
      exact closure_minimal hclosure isClosed_closure
    intro t
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hInterval t.property
  · intro t
    apply subset_closure
    have ht : IsBot t := by
      intro s
      change t.val ≤ s.val
      exact (t.property.2.trans (le_of_not_gt hT)).trans s.property.1
    change μ {f : Path T | f.val.leftLim t = f.val t} = 1
    simp [leftLim_eq_of_isBot ht]
