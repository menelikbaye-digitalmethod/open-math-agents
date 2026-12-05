import OMAStatements.S_mo_375813

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace OMA.S_mo_375813

def tail (R : ℝ) : Set (ℝ × ℝ) :=
  {z | R < z.1 ∧ 0 < z.2 ∧ z.2 < (z.1 ^ 2)⁻¹}

theorem tail_mono {R S : ℝ} (h : R ≤ S) : tail S ⊆ tail R :=
  fun _ hz => ⟨h.trans_lt hz.1, hz.2⟩

theorem tail_open {R : ℝ} (hR : 0 < R) : IsOpen (tail R) := by
  have he : tail R =
      {z : ℝ × ℝ | R < z.1} ∩ ({z | 0 < z.2} ∩ {z | z.2 * z.1 ^ 2 < 1}) := by
    ext z
    constructor
    · intro hz
      have hpos : 0 < z.1 ^ 2 := pow_pos (hR.trans hz.1) _
      refine ⟨hz.1, hz.2.1, (lt_div_iff₀ hpos).mp ?_⟩
      simpa only [one_div] using hz.2.2
    · intro hz
      have hpos : 0 < z.1 ^ 2 := pow_pos (hR.trans hz.1) _
      have hlt : z.2 < 1 / z.1 ^ 2 := (lt_div_iff₀ hpos).mpr hz.2.2
      exact ⟨hz.1, hz.2.1, by simpa only [one_div] using hlt⟩
  rw [he]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_snd.mul (continuous_fst.pow 2)) continuous_const))

theorem cusp_connected : IsConnected cusp := by
  let rectangle : Set (ℝ × ℝ) := Ioi (1 : ℝ) ×ˢ Ioo 0 1
  let shrink : (ℝ × ℝ) → ℝ × ℝ := fun z => (z.1, z.2 / z.1 ^ 2)
  have hc : Convex ℝ rectangle := (convex_Ioi _).prod (convex_Ioo _ _)
  have hne : rectangle.Nonempty := ⟨(2, 1 / 2), by norm_num [rectangle]⟩
  have hcontinuous : ContinuousOn shrink rectangle :=
    continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.div (continuous_fst.pow 2).continuousOn
        (fun z hz => pow_ne_zero _ (by have hz' : 1 < z.1 := hz.1; linarith)))
  have he : shrink '' rectangle = cusp := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw₁ : 1 < w.1 := hw.1
      have hw₂ : 0 < w.2 := hw.2.1
      have hw₃ : w.2 < 1 := hw.2.2
      have hpos : 0 < w.1 ^ 2 := by positivity
      refine ⟨hw₁, div_pos hw₂ hpos, ?_⟩
      simpa only [one_div] using (div_lt_div_of_pos_right hw₃ hpos)
    · intro hz
      have hz₁ : 1 < z.1 := hz.1
      have hz₂ : 0 < z.2 := hz.2.1
      have hpos : 0 < z.1 ^ 2 := by positivity
      refine ⟨(z.1, z.2 * z.1 ^ 2), ⟨hz.1, ?_, ?_⟩, ?_⟩
      · exact mul_pos hz₂ hpos
      · exact (lt_div_iff₀ hpos).mp (by simpa only [one_div] using hz.2.2)
      · exact Prod.ext rfl (mul_div_cancel_right₀ _ hpos.ne')
  exact he ▸ (hc.isConnected hne).image shrink hcontinuous

theorem tail_measure {R : ℝ} (hR : 0 < R) :
    volume (tail R) = ENNReal.ofReal R⁻¹ := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (tail_open hR).measurableSet]
  have fibres :
      (fun x : ℝ => volume (Prod.mk x ⁻¹' tail R)) =
        (Ioi R).indicator (fun x => ENNReal.ofReal (x ^ (-2 : ℝ))) := by
    funext x
    by_cases hx : x ∈ Ioi R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < x := hR.trans hx
      rw [show Prod.mk x ⁻¹' tail R = Ioo 0 (x ^ 2)⁻¹ by
        ext y
        change (R < x ∧ 0 < y ∧ y < (x ^ 2)⁻¹) ↔ _
        simp [show R < x from hx]]
      rw [Real.volume_Ioo, sub_zero, Real.rpow_neg hxpos.le, Real.rpow_two]
    · rw [indicator_of_notMem hx]
      rw [show Prod.mk x ⁻¹' tail R = ∅ by
        ext y
        exact ⟨fun hy => False.elim (hx hy.1), fun hy => False.elim hy⟩]
      simp
  rw [fibres, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (hR.trans hx).le _)]
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  norm_num [Real.rpow_neg_one]

theorem restricted_tail_measure {R : ℝ} (hR : 1 ≤ R) :
    cuspVolume (tail R) = ENNReal.ofReal R⁻¹ := by
  rw [cuspVolume, Measure.restrict_apply (tail_open (by linarith)).measurableSet]
  change volume (tail R ∩ tail 1) = _
  rw [inter_eq_left.mpr (tail_mono hR), tail_measure (by linarith)]

def plateau (R : ℝ) : Set (ℝ × ℝ) := tail (3 * R / 2) \ tail (5 * R / 2)

theorem plateau_measurable {R : ℝ} (hR : 0 < R) : MeasurableSet (plateau R) :=
  MeasurableSet.diff (tail_open (by linarith : 0 < 3 * R / 2)).measurableSet
    (tail_open (by linarith : 0 < 5 * R / 2)).measurableSet

theorem plateau_measure {R : ℝ} (hR : 1 ≤ R) :
    cuspVolume (plateau R) = ENNReal.ofReal (4 / (15 * R)) := by
  have ha : 1 ≤ 3 * R / 2 := by linarith
  have hb : 1 ≤ 5 * R / 2 := by linarith
  rw [plateau,
    measure_sdiff (tail_mono (by linarith : 3 * R / 2 ≤ 5 * R / 2))
      (tail_open (by linarith : 0 < 5 * R / 2)).measurableSet.nullMeasurableSet
      (by rw [restricted_tail_measure hb]; exact ENNReal.ofReal_ne_top),
    restricted_tail_measure ha, restricted_tail_measure hb, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  field_simp
  ring

noncomputable def baseBump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def testFunction (R : ℝ) (x : ℝ) : ℝ := baseBump (x / R)

theorem test_smooth (R : ℝ) : ContDiff ℝ ∞ (testFunction R) :=
  baseBump.contDiff.comp (contDiff_id.div_const R)

theorem test_deriv (R x : ℝ) :
    deriv (testFunction R) x = deriv baseBump (x / R) / R := by
  have hs : Differentiable ℝ (baseBump : ℝ → ℝ) :=
    baseBump.contDiff.differentiable (n := ∞) (by simp)
  have h := (hs (x / R)).hasDerivAt.comp x ((hasDerivAt_id x).div_const R)
  have hf : testFunction R = (baseBump : ℝ → ℝ) ∘ fun y => id y / R := by
    funext y; simp [testFunction]
  rw [hf, h.deriv]
  ring

theorem test_on_plateau {R : ℝ} (hR : 0 < R) {z : ℝ × ℝ}
    (hz : z ∈ plateau R) : testFunction R z.1 = 1 := by
  have hlow : 3 * R / 2 < z.1 := hz.1.1
  have hhigh : z.1 ≤ 5 * R / 2 := by
    by_contra! h
    exact hz.2 ⟨h, hz.1.2⟩
  apply baseBump.one_of_mem_closedBall
  change dist (z.1 / R) 2 ≤ 1 / 2
  rw [Real.dist_eq, abs_le]
  constructor
  · have := (lt_div_iff₀ hR).mpr (show (3 / 2 : ℝ) * R < z.1 by linarith)
    linarith
  · have := (div_le_iff₀ hR).mpr (show z.1 ≤ (5 / 2 : ℝ) * R by linarith)
    linarith

theorem test_zero_left {R x : ℝ} (hR : 0 < R) (hx : x ≤ R / 2) :
    testFunction R x = 0 ∧ deriv (testFunction R) x = 0 := by
  have hle : x / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
  have hd : 1 < dist (x / R) 2 := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  constructor
  · exact baseBump.zero_of_le_dist hd.le
  · rw [test_deriv]
    have hz : deriv baseBump (x / R) = 0 := by
      by_contra hn
      have hsup := support_deriv_subset (f := (baseBump : ℝ → ℝ)) hn
      rw [baseBump.tsupport_eq] at hsup
      exact hd.not_ge hsup
    rw [hz, zero_div]

theorem baseBump_derivative_bound : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖deriv baseBump x‖ ≤ K := by
  have hc := (baseBump.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hs := baseBump.hasCompactSupport.deriv
  obtain ⟨B, hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hB (Set.mem_range_self x)).trans (le_max_right _ _)⟩

theorem cusp_failure {p : ℝ≥0∞} (hp : 1 ≤ p) (C : ℝ≥0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      MemLp (fun z : ℝ × ℝ => f z.1) p cuspVolume ∧
      MemLp (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume ∧
      (C : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume <
        eLpNorm (fun z : ℝ × ℝ => f z.1 - ∫ w, f w.1 ∂cuspVolume) p cuspVolume := by
  obtain ⟨K, hK, hKbound⟩ := baseBump_derivative_bound
  let R : ℝ := max 4 (16 * C * K + 1)
  have hR₄ : 4 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hKscale : 16 * (C : ℝ) * K < R := by
    have := le_max_right (4 : ℝ) (16 * C * K + 1)
    linarith
  have hRhalf : 1 ≤ R / 2 := by linarith
  let f := testFunction R
  let T := tail (R / 2)
  let P := plateau R
  let μ := cuspVolume
  have hT : MeasurableSet T := (tail_open (by positivity)).measurableSet
  have hP : MeasurableSet P := plateau_measurable hR
  have hμT : μ T = ENNReal.ofReal ((R / 2)⁻¹) := restricted_tail_measure hRhalf
  have hμP : μ P = ENNReal.ofReal (4 / (15 * R)) := plateau_measure (by linarith)
  have hμP₀ : μ P ≠ 0 := by rw [hμP]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  letI : IsFiniteMeasure μ := ⟨by
    change cuspVolume univ < ⊤
    rw [cuspVolume, Measure.restrict_apply_univ]
    change volume (tail 1) < ⊤
    rw [tail_measure zero_lt_one]
    exact ENNReal.ofReal_lt_top⟩
  have hnonneg (x : ℝ) : 0 ≤ f x := baseBump.nonneg
  have hbounded (x : ℝ) : f x ≤ 1 := baseBump.le_one
  have hderiv (x : ℝ) : ‖deriv f x‖ ≤ K / R := by
    rw [test_deriv, norm_div, Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right (hKbound _) hR.le
  have hfcont : Continuous fun z : ℝ × ℝ => f z.1 :=
    (test_smooth R).continuous.comp continuous_fst
  have hdcont : Continuous fun z : ℝ × ℝ => deriv f z.1 :=
    ((test_smooth R).continuous_deriv (by simp)).comp continuous_fst
  have hflp (q : ℝ≥0∞) : MemLp (fun z : ℝ × ℝ => f z.1) q μ :=
    MemLp.of_bound hfcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hnonneg _)]; exact hbounded _)
  have hdlp : MemLp (fun z : ℝ × ℝ => deriv f z.1) p μ :=
    MemLp.of_bound hdcont.aestronglyMeasurable (K / R) (Filter.Eventually.of_forall fun z => hderiv z.1)
  refine ⟨f, test_smooth R, hflp p, hdlp, ?_⟩
  have haeset : ∀ᵐ z ∂μ, z ∈ cusp :=
    ae_restrict_mem (tail_open zero_lt_one).measurableSet
  have hleft {z : ℝ × ℝ} (hz : z ∈ cusp) (hnot : z ∉ T) : z.1 ≤ R / 2 := by
    by_contra! h
    exact hnot ⟨h, hz.2⟩
  let average : ℝ := ∫ z : ℝ × ℝ, f z.1 ∂μ
  have havg : average ≤ 1 / 2 := by
    have hind : Integrable (T.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) μ :=
      (integrable_const _).indicator hT
    have hcomp : (fun z : ℝ × ℝ => f z.1) ≤ᵐ[μ] T.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [haeset] with z hz
      by_cases h : z ∈ T
      · simpa only [indicator_of_mem h] using hbounded z.1
      · have h0 : f z.1 = 0 := (test_zero_left hR (hleft hz h)).1
        rw [indicator_of_notMem h, h0]
    have hb := integral_mono_ae (memLp_one_iff_integrable.mp (hflp 1)) hind hcomp
    rw [show (T.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) = T.indicator 1 from rfl,
      integral_indicator_one hT, measureReal_def, hμT,
      ENNReal.toReal_ofReal (by positivity)] at hb
    exact hb.trans (by rw [← one_div]; exact (div_le_iff₀ (by positivity)).2 (by linarith))
  have hlower : eLpNorm (P.indicator (fun _ : ℝ × ℝ => (1 / 2 : ℝ))) p μ ≤
      eLpNorm (fun z : ℝ × ℝ => f z.1 - average) p μ := by
    apply eLpNorm_mono
    intro z
    by_cases hz : z ∈ P
    · have h1 : f z.1 = 1 := test_on_plateau hR hz
      rw [indicator_of_mem hz, h1]
      simp only [Real.norm_eq_abs]
      calc
        |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
        _ ≤ 1 - average := by linarith
        _ ≤ |1 - average| := le_abs_self _
    · simp [indicator_of_notMem hz]
  have hupper : eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p μ ≤
      eLpNorm (T.indicator (fun _ : ℝ × ℝ => K / R)) p μ := by
    apply eLpNorm_mono_ae
    filter_upwards [haeset] with z hz
    by_cases h : z ∈ T
    · simpa only [indicator_of_mem h, Real.norm_of_nonneg (show 0 ≤ K / R by positivity)]
        using hderiv z.1
    · have h0 : deriv f z.1 = 0 := (test_zero_left hR (hleft hz h)).2
      rw [indicator_of_notMem h, h0]
  let e : ℝ := 1 / p.toReal
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := by
    by_cases hpt : p = ⊤
    · simp [e, hpt]
    · have hpreal : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
      dsimp [e]
      exact (div_le_one (by linarith)).mpr hpreal
  have hratio : μ T ≤ 8 * μ P := by
    rw [hμT, hμP, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div]
    apply (div_le_iff₀ (show 0 < R / 2 by positivity)).mpr
    field_simp
    linarith
  have hratio_pow : μ T ^ e ≤ 8 * μ P ^ e := calc
    μ T ^ e ≤ (8 * μ P) ^ e := ENNReal.rpow_le_rpow hratio he₀
    _ = (8 : ℝ≥0∞) ^ e * μ P ^ e := ENNReal.mul_rpow_of_nonneg _ _ he₀
    _ ≤ 8 * μ P ^ e := by
      gcongr
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ≥0∞) ≤ 8) he₁
  have hscale : (C : ℝ≥0∞) * ENNReal.ofReal (K / R) * 8 < ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    rw [mul_comm (C : ℝ), div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hR).mpr
    nlinarith
  have hpow₀ : μ P ^ e ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hμP₀) he₀).ne'
  have hpow_top : μ P ^ e ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg he₀ (by rw [hμP]; exact ENNReal.ofReal_ne_top)).ne
  calc
    (C : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p μ
        ≤ C * (ENNReal.ofReal (K / R) * μ T ^ e) := by
          gcongr
          refine hupper.trans ?_
          simpa [e, Real.enorm_eq_ofReal_abs, abs_of_nonneg (show 0 ≤ K / R by positivity)] using
            (eLpNorm_indicator_const_le (s := T) (μ := μ) (K / R) p)
    _ ≤ C * (ENNReal.ofReal (K / R) * (8 * μ P ^ e)) := by gcongr
    _ = (C * ENNReal.ofReal (K / R) * 8) * μ P ^ e := by simp only [mul_assoc]
    _ < ENNReal.ofReal (1 / 2) * μ P ^ e := by
      rw [mul_comm _ (μ P ^ e), mul_comm (ENNReal.ofReal (1 / 2))]
      exact ENNReal.mul_lt_mul_right hpow₀ hpow_top hscale
    _ ≤ eLpNorm (fun z : ℝ × ℝ => f z.1 - average) p μ := by
      simpa [e, eLpNorm_indicator_const' hP hμP₀ (zero_lt_one.trans_le hp).ne',
        Real.enorm_eq_ofReal_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using hlower

end OMA.S_mo_375813

theorem OMA.solution : type_of% @OMA.S_mo_375813.main := by
  open OMA.S_mo_375813 in
  exact ⟨tail_open zero_lt_one, cusp_connected, by
      change volume (tail 1) = 1
      rw [tail_measure zero_lt_one]; simp,
    fun p hp C => cusp_failure hp C⟩
