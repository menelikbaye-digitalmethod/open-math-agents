import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1

open Set MeasureTheory Filter Topology
open scoped Pointwise ENNReal

private theorem compact_inside_finite_hull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L U : Set E}
    (hL : IsCompact L) (hU : IsOpen U) (hconv : Convex ℝ U) (hLU : L ⊆ U) :
    ∃ F : Finset E, L ⊆ interior (convexHull ℝ (F : Set E)) ∧
      convexHull ℝ (F : Set E) ⊆ U := by
  classical
  choose b hb hsub using fun x : L =>
    exists_mem_interior_convexHull_affineBasis (hU.mem_nhds (hLU x.2))
  obtain ⟨T, hT⟩ := hL.elim_finite_subcover
    (fun x : L => interior (convexHull ℝ (range (b x)))) (fun _ => isOpen_interior) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hb ⟨x, hx⟩⟩)
  let F := T.biUnion fun x => Finset.univ.image (b x)
  refine ⟨F, ?_, convexHull_min ?_ hconv⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT hx)
    obtain ⟨hiT, hxi⟩ := Set.mem_iUnion.mp hi
    apply interior_mono (convexHull_mono (t := (F : Set E)) ?_) hxi
    rintro _ ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  · intro x hx
    obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp (show x ∈ F from hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
    exact hsub i (subset_convexHull ℝ _ (mem_range_self j))

private theorem smul_add_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {a r : ℝ} (hK : Convex ℝ K)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : Metric.ball 0 r ⊆ K) :
    a • K + Metric.ball 0 ((1 - a) * r) ⊆ K := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
  have hpos : 0 < 1 - a := sub_pos.mpr ha'
  have hz' : (1 - a)⁻¹ • z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_lt_iff₀ hpos]
    simpa [Metric.mem_ball, mul_comm] using hz
  simpa [smul_smul, mul_inv_cancel₀ hpos.ne'] using
    hK hx (hb hz') ha hpos.le (by ring : a + (1 - a) = 1)


open OMA.S_wp_ehrhart_s_volume_conjecture

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem real_volume_smul {n : ℕ} (P : Set (E n)) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (a • P) = a ^ n * volume.real P := by
  rw [Measure.real_def, Measure.addHaar_smul_of_nonneg volume ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha _)]
  simp [Measure.real_def]

private theorem scale_near_one (n : ℕ) (V : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧ V - δ < a ^ n * V := by
  have hcont : Continuous (fun a : ℝ => a ^ n * V) := (continuous_id.pow _).mul continuous_const
  have hlim : Tendsto (fun a : ℝ => a ^ n * V) (𝓝[Ioo (1 / 2) 1] 1) (𝓝 V) := by
    simpa only [ContinuousWithinAt, one_pow, one_mul] using hcont.continuousAt.continuousWithinAt
      (s := Ioo (1 / 2 : ℝ) 1) (x := 1)
  have := right_nhdsWithin_Ioo_neBot (show (1 / 2 : ℝ) < 1 by norm_num)
  have ha' : ∀ᶠ a in 𝓝[Ioo (1 / 2 : ℝ) 1] 1, a ∈ Ioo (1 / 2 : ℝ) 1 :=
    self_mem_nhdsWithin
  have hv' : ∀ᶠ a in 𝓝[Ioo (1 / 2 : ℝ) 1] 1, V - δ < a ^ n * V :=
    hlim (Ioi_mem_nhds (show V - δ < V by linarith))
  obtain ⟨a, ha, hv⟩ := (ha'.and hv').exists
  exact ⟨a, ha.1, ha.2, hv⟩

private theorem small_centroid {n : ℕ} {P K : Set (E n)} (hPK : P ⊆ K)
    (hP : IsCompact P) (hK : IsCompact K) (hc : centerOfMass K = 0)
    {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    ‖centerOfMass P‖ ≤ (volume.real P)⁻¹ * (R * (volume.real K - volume.real P)) := by
  have hmoment : (∫ x in K, x) = 0 := by
    by_cases h0 : volume K = 0
    · exact setIntegral_measure_zero _ h0
    · have hne := (ENNReal.toReal_pos h0 hK.measure_ne_top).ne'
      exact (smul_eq_zero.mp hc).resolve_left (inv_ne_zero hne)
  have hdiff : (∫ x in K \ P, x) = -(∫ x in P, x) := by
    have hf : IntegrableOn (fun x : E n => x) K volume :=
      continuousOn_id.integrableOn_compact hK
    rw [setIntegral_sdiff hP.isClosed.measurableSet hf hPK, hmoment, zero_sub]
  have hbound := norm_setIntegral_le_of_norm_le_const
    ((measure_mono (μ := (volume : Measure (E n))) (show K \ P ⊆ K from sdiff_subset)).trans_lt
      hK.measure_lt_top)
    (fun x (hx : x ∈ K \ P) => hR x hx.1)
  rw [hdiff, norm_neg, measureReal_sdiff hPK hP.isClosed.measurableSet hK.measure_ne_top] at hbound
  rw [centerOfMass, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

private theorem centered_homothety {n : ℕ} {P : Set (E n)} (hP : IsCompact P)
    (hV : 0 < volume.real P) {a : ℝ} (ha : 0 < a) :
    let c := centerOfMass P
    let Q := a • ((fun x => -c + x) '' P)
    centerOfMass Q = 0 ∧ volume.real Q = a ^ n * volume.real P := by
  intro c Q
  let P' := (fun x => -c + x) '' P
  have hmp : MeasurePreserving (fun x => -c + x) (volume : Measure (E n)) volume :=
    measurePreserving_add_left volume (-c)
  have hemb : MeasurableEmbedding (fun x => -c + x) :=
    (MeasurableEquiv.addLeft (-c)).measurableEmbedding
  have hvol : volume P' = volume P := by
    have hpre : P' = (fun x => c + x) ⁻¹' P := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [add_assoc] using hx
      · intro hy
        exact ⟨c + y, hy, by simp⟩
    rw [hpre]
    exact (measurePreserving_add_left (volume : Measure (E n)) c).measure_preimage
      hP.isClosed.measurableSet.nullMeasurableSet
  have hmoment : (∫ x in P', x) = 0 := by
    calc
      (∫ x in P', x) = ∫ x in P, -c + x := hmp.setIntegral_image_emb hemb id P
      _ = volume.real P • (-c) + ∫ x in P, x := by
        have h1 : IntegrableOn (fun _ : E n => -c) P volume :=
          continuousOn_const.integrableOn_compact hP
        have h2 : IntegrableOn (fun x : E n => x) P volume :=
          continuousOn_id.integrableOn_compact hP
        rw [integral_add h1 h2, setIntegral_const]
      _ = 0 := by
        have hV' : (volume P).toReal ≠ 0 := hV.ne'
        simp only [c, centerOfMass, smul_neg, Measure.real_def, smul_smul, mul_inv_cancel₀ hV',
          one_smul, neg_add_cancel]
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (E n))
    (fun x => x) P' ha
  rw [integral_smul, hmoment, smul_zero] at hscale
  have hpow : ((a ^ Module.finrank ℝ (E n))⁻¹) ≠ 0 := by positivity
  have hQ : (∫ x in Q, x) = 0 := (smul_eq_zero.mp hscale.symm).resolve_left hpow
  refine ⟨by simp [centerOfMass, hQ], ?_⟩
  rw [show Q = a • P' from rfl, real_volume_smul P' ha.le, Measure.real_def, hvol]
  rfl

open OMA.R_wp_ehrhart_s_volume_conjecture_R1

theorem OMA.solution : OMA.R_wp_ehrhart_s_volume_conjecture_R1.H3 := by
  classical
  intro n K ε _ hε hK hcompact _ hlattice hcenter
  have hzero : (0 : E n) ∈ interior K := by
    have : (0 : E n) ∈ interior K ∩ integerLattice n := by rw [hlattice]; simp
    exact this.1
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hzero)
  have hrK' := hrK.trans interior_subset
  let B : Set (E n) := Metric.ball 0 (r / 2)
  have hr2 : 0 < r / 2 := by linarith
  have hBK : B ⊆ K := (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans hrK'
  have hmB : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr2⟩).ne'
    ((measure_mono hBK).trans_lt hcompact.measure_lt_top).ne
  obtain ⟨a, ha0, ha1, haV⟩ := scale_near_one n (volume.real K) (show 0 < ε / 2 by linarith)
  have ha : 0 < a := by linarith
  obtain ⟨R, hR, hRK⟩ := hcompact.isBounded.exists_pos_norm_le
  let η := min (r / 2) ((1 - a) * r)
  have hη : 0 < η := lt_min hr2 (mul_pos (sub_pos.mpr ha1) hr)
  let δ := min (ε / 2) (η * volume.real B / R)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hη hmB) hR)
  obtain ⟨t, ht0, ht1, htV⟩ := scale_near_one n (volume.real K) hδ
  have ht : 0 < t := by linarith
  have htK : t • K ⊆ interior K := by
    rintro _ ⟨x, hx, rfl⟩
    apply hK.combo_self_interior_subset_interior ht.le (sub_pos.mpr ht1)
      (by ring : t + (1 - t) = 1)
    exact ⟨t • x, ⟨x, hx, rfl⟩, 0, ⟨0, hzero, smul_zero _⟩, add_zero _⟩
  have hBt : B ⊆ t • K := by
    intro x hx
    refine ⟨t⁻¹ • x, hrK' ?_, ?_⟩
    swap
    · change t • (t⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    change x ∈ Metric.ball 0 (r / 2) at hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]
    nlinarith
  have hct : IsCompact (t • K) := hcompact.image (continuous_id.const_smul t)
  obtain ⟨F, htP, hPint⟩ := compact_inside_finite_hull hct isOpen_interior hK.interior htK
  let P := convexHull ℝ (F : Set (E n))
  have hP : IsCompact P := F.finite_toSet.isCompact_convexHull ℝ
  have hPK : P ⊆ K := hPint.trans interior_subset
  have hBP : B ⊆ P := hBt.trans (htP.trans interior_subset)
  have hPV : volume.real B ≤ volume.real P := measureReal_mono hBP hP.measure_ne_top
  have hPpos : 0 < volume.real P := hmB.trans_le hPV
  have hloss : volume.real K - volume.real P < δ := by
    rw [← real_volume_smul K ht.le] at htV
    have := measureReal_mono (μ := (volume : Measure (E n))) (htP.trans interior_subset) hP.measure_ne_top
    linarith
  let c := centerOfMass P
  have hcSmall : ‖c‖ < η := by
    apply (small_centroid hPK hP hcompact hcenter hRK).trans_lt
    rw [← div_eq_inv_mul, div_lt_iff₀ hPpos]
    have h1 : volume.real K - volume.real P < η * volume.real B / R :=
      hloss.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ hR).mp h1
    have h3 := mul_le_mul_of_nonneg_left hPV hη.le
    linarith
  have hcP : c ∈ interior P := htP (hBt (by
    change c ∈ Metric.ball 0 (r / 2)
    simpa [Metric.mem_ball] using hcSmall.trans_le (min_le_left _ _)))
  let Q := a • ((fun x => -c + x) '' P)
  have hQK : Q ⊆ K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change a • (-c + x) ∈ K
    rw [smul_add, add_comm]
    apply smul_add_ball_subset hK ha.le ha1 hrK'
    refine ⟨a • x, ⟨x, hPK hx, rfl⟩, a • -c, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ha]
    have hnorm : a * ‖c‖ ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg _) ha1.le
    exact hnorm.trans_lt (hcSmall.trans_le (min_le_right _ _))
  have hQzero : (0 : E n) ∈ interior Q := by
    change (0 : E n) ∈ interior (a • ((fun x => -c + x) '' P))
    rw [interior_smul₀ ha.ne']
    refine ⟨0, ?_, smul_zero _⟩
    have h := ((Homeomorph.addLeft (-c)).image_interior P).symm
    change interior ((fun x => -c + x) '' P) = (fun x => -c + x) '' interior P at h
    rw [h]
    exact ⟨c, hcP, neg_add_cancel _⟩
  have hQlat : interior Q ∩ integerLattice n = {0} := by
    apply Set.Subset.antisymm
    · rw [← hlattice]
      exact inter_subset_inter (interior_mono hQK) Subset.rfl
    · exact singleton_subset_iff.mpr ⟨hQzero, fun i => ⟨0, by simp⟩⟩
  obtain ⟨hQcenter, hQvolume⟩ := centered_homothety hP hPpos ha
  have hQlim : volume.real K ≤ volume.real Q + ε := by
    change volume.real Q = _ at hQvolume
    rw [hQvolume]
    have hpow : a ^ n ≤ 1 := pow_le_one₀ ha.le ha1.le
    have hδ' : volume.real K - volume.real P < ε / 2 :=
      hloss.trans_le (min_le_left _ _)
    have hscaled := mul_le_of_le_one_left (sub_nonneg.mpr (measureReal_mono (μ := (volume : Measure (E n))) hPK
      hcompact.measure_ne_top)) hpow
    linarith [haV]
  have hQfinite : volume Q ≠ ∞ := ((measure_mono hQK).trans_lt hcompact.measure_lt_top).ne
  have hbound : volume K ≤ volume Q + ENNReal.ofReal ε := by
    apply (ENNReal.toReal_le_toReal hcompact.measure_ne_top (ENNReal.add_ne_top.mpr
      ⟨hQfinite, ENNReal.ofReal_ne_top⟩)).mp
    rw [ENNReal.toReal_add hQfinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
    exact hQlim
  let S := F.image (fun x => a • (-c + x))
  have hS : convexHull ℝ (S : Set (E n)) = Q := by
    rw [Finset.coe_image, ← Set.image_image]
    change convexHull ℝ (a • ((-c) +ᵥ (F : Set (E n)))) = Q
    rw [convexHull_smul, convexHull_vadd]
    rfl
  refine ⟨S, ?_⟩
  rw [hS]
  exact ⟨⟨0, hQzero⟩, hQlat, hQcenter, hbound⟩

