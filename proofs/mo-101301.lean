import OMAStatements.S_mo_101301

open MeasureTheory Set Filter
open scoped Topology ENNReal Pointwise InnerProductSpace ComplexOrder
namespace OMA.S_mo_101301

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem exists_compact_symmetric (C : Set G) (hC : C ∈ 𝓝 (0 : G)) :
    ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (0 : G) ∧ -K = K ∧ K + K ⊆ C := by
  have ht : Tendsto (fun p : G × G => p.1 + p.2) (𝓝 ((0 : G), (0 : G))) (𝓝 0) := by
    simpa using (continuous_add.tendsto ((0 : G), (0 : G)))
  rw [nhds_prod_eq] at ht
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp (ht hC)
  obtain ⟨L, ⟨hLn, hLc⟩, hL⟩ := (compact_basis_nhds (0 : G)).mem_iff.mp (inter_mem hU hV)
  refine ⟨L ∩ -L, hLc.inter_right (hLc.neg.isClosed), inter_mem hLn ?_, ?_, ?_⟩
  · have hn : Tendsto (fun x : G => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : G))
    exact hn hLn
  · ext x
    change (-x ∈ L ∩ -L) ↔ x ∈ L ∩ -L
    simp only [mem_inter_iff, Set.mem_neg, neg_neg]
    exact and_comm
  · rintro x ⟨a, ha, b, hb, rfl⟩
    have hab : (a, b) ∈ U ×ˢ V := ⟨(hL ha.1).1, (hL hb.1).2⟩
    exact hUV hab

variable (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] (K : Set G) (hK : IsCompact K)

private noncomputable def translatedIndicator (x : G) : Lp ℂ 2 μ :=
  Lp.compMeasurePreserving
    ((⟨fun p : G × G => p.2 - p.1, by fun_prop⟩ : C(G × G, G)).curry x)
    (measurePreserving_sub_right μ x)
    (indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := μ)).ne (1 : ℂ))

private theorem continuous_translatedIndicator : Continuous (translatedIndicator μ K hK) := by
  exact continuous_const.compMeasurePreservingLp
    (ContinuousMap.continuous _) (fun x => measurePreserving_sub_right μ x) (by norm_num)

omit [LocallyCompactSpace G] [μ.Regular] in
private theorem translatedIndicator_ae_eq (x : G) :
    ⇑(translatedIndicator μ K hK x) =ᵐ[μ] fun t => K.indicator (fun _ => (1 : ℂ)) (t - x) := by
  let w := indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := μ)).ne (1 : ℂ)
  have heq : ⇑w =ᵐ[μ] K.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hmp := measurePreserving_sub_right μ x
  exact (Lp.coeFn_compMeasurePreserving w hmp).trans (heq.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae)

omit [LocallyCompactSpace G] [μ.Regular] in
private theorem inner_translatedIndicator (x y : G) :
    ⟪translatedIndicator μ K hK x, translatedIndicator μ K hK y⟫_ℂ =
      ∫ t, ⟪K.indicator (fun _ => (1 : ℂ)) (t - x),
             K.indicator (fun _ => (1 : ℂ)) (t - y)⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [translatedIndicator_ae_eq μ K hK x, translatedIndicator_ae_eq μ K hK y] with t hx hy
  rw [hx, hy]

omit [LocallyCompactSpace G] [μ.Regular] in
private theorem inner_translatedIndicator_sub (x y : G) :
    ⟪translatedIndicator μ K hK x, translatedIndicator μ K hK y⟫_ℂ =
      ⟪translatedIndicator μ K hK 0, translatedIndicator μ K hK (y - x)⟫_ℂ := by
  simp only [inner_translatedIndicator, sub_zero]
  conv_rhs => rw [← integral_sub_right_eq_self (μ := μ) _ x]
  congr 1
  funext t
  rw [sub_sub_sub_cancel_right]

private noncomputable def correlation (x : G) : ℂ :=
  ⟪translatedIndicator μ K hK 0, translatedIndicator μ K hK x⟫_ℂ

omit [LocallyCompactSpace G] [μ.Regular] in
private theorem correlation_eq_overlap (x : G) :
    correlation μ K hK x = (μ.real (K ∩ (fun t => t - x) ⁻¹' K) : ℂ) := by
  rw [correlation, inner_translatedIndicator]
  have hm : MeasurableSet (K ∩ (fun t : G => t - x) ⁻¹' K) :=
    hK.measurableSet.inter ((measurePreserving_sub_right μ x).measurable hK.measurableSet)
  have hI : (∫ t, (K ∩ (fun t => t - x) ⁻¹' K).indicator (fun _ => (1 : ℂ)) t ∂μ)
      = (μ.real (K ∩ (fun t => t - x) ⁻¹' K) : ℂ) := by
    simpa [Complex.real_smul] using integral_indicator_const (μ := μ) (1 : ℂ) hm
  rw [← hI]
  congr 1
  funext t
  by_cases ht : t ∈ K <;> by_cases hs : t - x ∈ K <;> simp [ht, hs]

omit [LocallyCompactSpace G] [μ.Regular] in
private theorem correlation_eq_convolution
    (hsym : -K = K) :
    correlation μ K hK =
      indicatorConvolution μ K := by
  classical
  funext x
  rw [correlation, inner_translatedIndicator, indicatorConvolution, MeasureTheory.convolution_mul]
  congr 1
  funext t
  have h : t - x ∈ K ↔ x - t ∈ K := by
    calc
      t - x ∈ K ↔ t - x ∈ -K := by rw [hsym]
      _ ↔ x - t ∈ K := by rw [Set.mem_neg, neg_sub]
  by_cases ht : t ∈ K <;> by_cases hs : t - x ∈ K <;>
    simp [ht, hs, show x - t ∈ K ↔ t - x ∈ K from h.symm]

private theorem correlation_qualifies (hKn : K ∈ 𝓝 (0 : G)) (hsym : -K = K) :
    Qualifies μ (K + K) (correlation μ K hK) := by
  have hcont : Continuous (correlation μ K hK) :=
    continuous_const.inner (continuous_translatedIndicator μ K hK)
  have hsum : IsCompact (K + K) := hK.add hK
  have hsupport : tsupport (correlation μ K hK) ⊆ K + K := by
    refine closure_minimal ?_ hsum.isClosed
    intro x hx
    by_contra hxK
    apply hx
    rw [correlation_eq_convolution μ K hK hsym, indicatorConvolution,
      MeasureTheory.convolution_mul]
    have hzero (t : G) : K.indicator (fun _ => (1 : ℂ)) t *
        K.indicator (fun _ => (1 : ℂ)) (x - t) = 0 := by
      by_cases ht : t ∈ K
      · have hxt : x - t ∉ K := fun hxt => hxK ⟨x - t, hxt, t, ht, sub_add_cancel x t⟩
        simp [hxt]
      · simp [ht]
    simp only [hzero, integral_zero]
  unfold Qualifies
  refine ⟨hcont, ?_, ?_, hcont.integrable_of_hasCompactSupport
    (hsum.of_isClosed_subset isClosed_closure hsupport), hsupport, ?_⟩
  · rw [correlation_eq_overlap μ K hK]
    simp only [sub_zero, preimage_id', inter_self, Complex.ofReal_ne_zero, Measure.real]
    exact (ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hKn).ne'
      (hK.measure_lt_top (μ := μ)).ne).ne'
  · intro x
    rw [correlation_eq_overlap μ K hK]
    simp [Measure.real, ENNReal.toReal_nonneg]
  · intro n x
    have hM : (fun i j => correlation μ K hK (x j - x i) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.gram ℂ (fun i => translatedIndicator μ K hK (x i)) := by
      ext i j
      exact (inner_translatedIndicator_sub μ K hK (x i) (x j)).symm
    rw [hM]
    exact Matrix.posSemidef_gram ℂ (fun i => translatedIndicator μ K hK (x i))

private theorem indicatorConvolution_qualifies (C : Set G) (h : Admissible C K) :
    Qualifies μ C (indicatorConvolution μ K) := by
  obtain ⟨hK, hKn, hsym, _, hKK⟩ := h
  rw [← correlation_eq_convolution μ K hK hsym]
  obtain ⟨hcont, hne, hpos, hint, hsupp, hgram⟩ :=
    correlation_qualifies μ K hK hKn hsym
  exact ⟨hcont, hne, hpos, hint, hsupp.trans hKK, hgram⟩

end OMA.S_mo_101301

open OMA.S_mo_101301

theorem OMA.solution : type_of% @OMA.S_mo_101301.main := by
  intro G _ _ _ _ _ _ _ μ _ _ C _ hC
  obtain ⟨K, hK, hKn, hsym, hKK⟩ := exists_compact_symmetric C hC
  have hKC : K ⊆ C := by
    intro x hx
    exact hKK ⟨x, hx, 0, mem_of_mem_nhds hKn, add_zero x⟩
  have h : Admissible C K := ⟨hK, hKn, hsym, hKC, hKK⟩
  have hworks : ∀ L : Set G, Admissible C L → Qualifies μ C (indicatorConvolution μ L) :=
    fun L hL => indicatorConvolution_qualifies μ L C hL
  exact ⟨⟨indicatorConvolution μ K, hworks K h⟩, ⟨K, h⟩, hworks⟩
