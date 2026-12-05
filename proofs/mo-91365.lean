import OMAStatements.S_mo_91365

open MeasureTheory Complex

namespace OMA.P_mo_91365

lemma inv_locallyIntegrable : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  have hdim : 1 ≤ Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  have hα : (1 : ℝ) < Module.finrank ℝ ℂ := by norm_num [Complex.finrank_real_complex]
  have h_decay : ∀ᵐ z : ℂ ∂volume, ‖z⁻¹‖ ≤ 1 * ‖z‖ ^ (-(1 : ℝ)) := by
    refine ae_of_all _ fun z => ?_
    by_cases hz : z = 0
    · subst hz; simp
    · rw [norm_inv, one_mul, Real.rpow_neg (norm_nonneg z), Real.rpow_one]
  have h_meas : AEStronglyMeasurable (fun z : ℂ => z⁻¹) volume :=
    (Measurable.inv measurable_id).aestronglyMeasurable
  exact MeasureTheory.locallyIntegrable_of_norm_le_rpow hdim hα h_decay h_meas

lemma weight_props (z₀ : ℂ) :
    let w : ℂ → ℝ := fun z => if z = z₀ then 1 else Real.exp (-1 / ‖z - z₀‖)
    (∀ z, 0 < w z) ∧ (∀ z, w z ≤ 1) ∧ Measurable w ∧ LocallyIntegrable w volume := by
  intro w
  have hw_pos : ∀ z, 0 < w z := fun z => by
    by_cases h : z = z₀
    · simp [w, h]
    · simp [w, h, Real.exp_pos]
  have hw_le : ∀ z, w z ≤ 1 := fun z => by
    by_cases h : z = z₀
    · simp [w, h]
    · simp only [w, h, ↓reduceIte, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)
  have hw_meas : Measurable w :=
    Measurable.ite (measurableSet_singleton z₀) measurable_const (by fun_prop)
  have hw_loc : LocallyIntegrable w volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine IntegrableOn.of_bound hK.measure_lt_top hw_meas.aestronglyMeasurable.restrict 1 ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (hw_pos z).le]
    exact hw_le z
  exact ⟨hw_pos, hw_le, hw_meas, hw_loc⟩

end OMA.P_mo_91365

theorem OMA.solution : type_of% @OMA.S_mo_91365.main := by
  refine ⟨OMA.P_mo_91365.inv_locallyIntegrable, ?_⟩
  intro U hU_open hU_bdd hU_ne p hp
  obtain ⟨z₀, hz₀⟩ := hU_ne
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  let δ : ℝ := R₀ / 4
  have hδ : 0 < δ := by positivity
  have hball4δ : Metric.ball z₀ (4 * δ) ⊆ U := by
    rw [show 4 * δ = R₀ by dsimp only [δ]; ring]
    exact hR₀_sub
  let w : ℂ → ℝ := fun z => if z = z₀ then 1 else Real.exp (-1 / ‖z - z₀‖)
  obtain ⟨hw_pos, hw_le, hw_meas, hw_loc⟩ := OMA.P_mo_91365.weight_props z₀
  refine ⟨w, hw_pos, hw_loc, ?_⟩
  intro C
  let φ : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let B₁ : Set ℂ := Metric.ball (z₀ + ((2 * δ : ℝ) : ℂ)) (δ / 2)
  have hB₁_sub : B₁ ⊆ U := by
    intro z hz
    apply hball4δ
    rw [Metric.mem_ball] at hz ⊢
    calc dist z z₀ ≤ dist z (z₀ + ((2 * δ : ℝ) : ℂ)) + dist (z₀ + ((2 * δ : ℝ) : ℂ)) z₀ :=
          dist_triangle _ _ _
      _ < δ / 2 + ‖((2 * δ : ℝ) : ℂ)‖ := by
          refine add_lt_add_of_lt_of_le hz ?_
          simp [dist_eq_norm]
      _ = δ / 2 + 2 * δ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ < 4 * δ := by linarith
  have hB₁_vol : 0 < volume.real B₁ := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
      NNReal.coe_real_pi]
    positivity
  have hw_B₁ : ∀ z ∈ B₁, Real.exp (-2 / (3 * δ)) ≤ w z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hnorm : 3 * δ / 2 < ‖z - z₀‖ := by
      have h1 := norm_sub_norm_le ((2 * δ : ℝ) : ℂ) (z₀ + ((2 * δ : ℝ) : ℂ) - z)
      have heq : ((2 * δ : ℝ) : ℂ) - (z₀ + ((2 * δ : ℝ) : ℂ) - z) = z - z₀ := by ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev] at h1
      linarith
    have hne : z ≠ z₀ := by
      intro heq
      rw [heq, sub_self, norm_zero] at hnorm
      linarith
    simp only [w, hne, ↓reduceIte, Real.exp_le_exp]
    rw [show -2 / (3 * δ) = -(1 / (3 * δ / 2)) by ring, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) hnorm.le)
  let c₁ : ℝ := (2 / (49 * δ)) * (Real.pi / 64)
  have hc₁ : 0 < c₁ := by positivity
  let A : ℝ := (c₁ ^ p * Real.exp (-2 / (3 * δ))) * volume.real B₁
  have hA : 0 < A := by positivity
  let Krhs : ℝ := max 0 C * (Real.pi / 16)
  have h_tendsto : Filter.Tendsto
      (fun r : ℝ => r ^ (2 * p - 2) * Real.exp (4 / (5 * r)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hinv_tend : Filter.Tendsto (fun r : ℝ => r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero
    have hlim0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p - 2) (4 / 5) (by norm_num)).comp
      hinv_tend
    have hpos_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < r⁻¹ ^ (2 * p - 2) * Real.exp (-(4 / 5) * r⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      positivity
    have h_inv_atTop := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0 hpos_ev)
    refine h_inv_atTop.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    dsimp only [Pi.inv_apply, Function.comp_apply]
    rw [mul_inv, ← Real.exp_neg, Real.inv_rpow hr.le, inv_inv]
    ring_nf
  have h_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Krhs < A * r ^ (2 * p - 2) * Real.exp (4 / (5 * r)) := by
    have h1 := (Filter.Tendsto.const_mul_atTop hA h_tendsto).eventually_gt_atTop Krhs
    filter_upwards [h1] with r hr
    linarith
  have h_small : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < δ / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have h_pos_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < r := self_mem_nhdsWithin
  obtain ⟨r, hr_mem, hr_lt, hr_ineq⟩ := (h_pos_ev.and (h_small.and h_ev)).exists
  have hr_pos : 0 < r := hr_mem
  let cr : ℂ := z₀ + (r : ℂ)
  let f : ℂ → ℂ := fun y => ((φ ((r : ℂ)⁻¹ * (y - cr)) : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℂ => (r : ℂ)⁻¹ * (y - cr)) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp haff)
  have hf_supp : Function.support f ⊆ Metric.ball cr (r / 4) := by
    intro y hy
    rw [Function.mem_support] at hy
    have hφ0 : φ ((r : ℂ)⁻¹ * (y - cr)) ≠ 0 := by
      intro h0
      apply hy
      simp [f, h0]
    rw [← Function.mem_support, φ.support_eq] at hφ0
    have hmem := hφ0
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le] at hmem
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - cr‖ = r * (r⁻¹ * ‖y - cr‖) := by field_simp
      _ < r * (1 / 4) := by gcongr
      _ = r / 4 := by ring
  have htsupp_cb : tsupport f ⊆ Metric.closedBall cr (r / 4) :=
    closure_minimal (hf_supp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hf_cs : HasCompactSupport f :=
    (isCompact_closedBall cr (r / 4)).of_isClosed_subset isClosed_closure htsupp_cb
  have hcb_ballδ : Metric.closedBall cr (r / 4) ⊆ Metric.ball z₀ δ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - z₀‖ = ‖(y - cr) + (r : ℂ)‖ := by simp [cr]; ring_nf
      _ ≤ ‖y - cr‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ ≤ r / 4 + r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        linarith
      _ = 5 * r / 4 := by ring
      _ < δ := by linarith
  have htsupp_U : tsupport f ⊆ U := by
    intro y hy
    exact hball4δ (Metric.ball_subset_ball (by linarith) (hcb_ballδ (htsupp_cb hy)))
  have hf_norm_le : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  have hp_pos : 0 < p := by linarith
  have hU_fin : volume U < ⊤ := hU_bdd.measure_lt_top
  have h_rhs_int : IntegrableOn (fun z => ‖f z‖ ^ p * w z) U volume := by
    refine IntegrableOn.of_bound hU_fin ?_ 1 ?_
    · exact ((hf_cd.continuous.norm.rpow_const (fun _ => Or.inr hp_pos.le)).measurable.mul
        hw_meas).aestronglyMeasurable.restrict
    · refine ae_of_all _ fun z => ?_
      have hnn : 0 ≤ ‖f z‖ ^ p * w z := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_pos z).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_one₀ (Real.rpow_le_one (norm_nonneg _) (hf_norm_le z) hp_pos.le)
        (hw_pos z).le (hw_le z)
  have h_rhs_le : ∫ z in U, ‖f z‖ ^ p * w z ≤ (Real.pi / 16) * r ^ 2 * Real.exp (-4 / (5 * r)) := by
    let E : ℝ := Real.exp (-4 / (5 * r))
    have hE_nn : 0 ≤ E := (Real.exp_pos _).le
    have h_ind_int : Integrable (Set.indicator (Metric.ball cr (r / 4)) (fun _ => E)) volume :=
      (integrableOn_const (by
        rw [Complex.volume_ball]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          ENNReal.coe_ne_top)).integrable_indicator measurableSet_ball
    have h_pt : ∀ z ∈ U, ‖f z‖ ^ p * w z ≤ Set.indicator (Metric.ball cr (r / 4)) (fun _ => E) z := by
      intro z _
      by_cases hz : z ∈ Metric.ball cr (r / 4)
      · rw [Set.indicator_of_mem hz]
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_pos : 3 * r / 4 < ‖z - z₀‖ := by
          have h1 := norm_sub_norm_le (r : ℂ) (cr - z)
          have heq : (r : ℂ) - (cr - z) = z - z₀ := by simp [cr]; ring
          rw [heq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_sub_rev] at h1
          linarith
        have hz_up : ‖z - z₀‖ < 5 * r / 4 := by
          calc ‖z - z₀‖ = ‖(z - cr) + (r : ℂ)‖ := by simp [cr]; ring_nf
            _ ≤ ‖z - cr‖ + ‖(r : ℂ)‖ := norm_add_le _ _
            _ < r / 4 + r := by
              rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
              linarith
            _ = 5 * r / 4 := by ring
        have hne : z ≠ z₀ := by
          intro h0
          rw [h0, sub_self, norm_zero] at hz_pos
          linarith
        have hwz : w z ≤ E := by
          simp only [w, hne, ↓reduceIte, E, Real.exp_le_exp]
          rw [show -4 / (5 * r) = -(1 / (5 * r / 4)) by ring, neg_div]
          exact neg_le_neg (one_div_le_one_div_of_le (by linarith) hz_up.le)
        calc ‖f z‖ ^ p * w z ≤ 1 * w z := by
              gcongr
              exact Real.rpow_le_one (norm_nonneg _) (hf_norm_le z) hp_pos.le
          _ = w z := one_mul _
          _ ≤ E := hwz
      · rw [Set.indicator_of_notMem hz]
        have hf0 : f z = 0 := Function.notMem_support.mp (fun h => hz (hf_supp h))
        simp [hf0, Real.zero_rpow hp_pos.ne']
    calc ∫ z in U, ‖f z‖ ^ p * w z
        ≤ ∫ z in U, Set.indicator (Metric.ball cr (r / 4)) (fun _ => E) z :=
          setIntegral_mono_on h_rhs_int h_ind_int.integrableOn hU_open.measurableSet h_pt
      _ ≤ ∫ z, Set.indicator (Metric.ball cr (r / 4)) (fun _ => E) z :=
          setIntegral_le_integral h_ind_int (ae_of_all _ fun z =>
            Set.indicator_nonneg (fun _ _ => hE_nn) z)
      _ = volume.real (Metric.ball cr (r / 4)) * E := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      _ = (Real.pi / 16) * r ^ 2 * Real.exp (-4 / (5 * r)) := by
          rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
            NNReal.coe_real_pi]
          dsimp only [E]
          ring
  let g : ℂ → ℂ := fun z => z⁻¹
  have hconv_cont : Continuous (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) :=
    hf_cs.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ) hf_cd.continuous
      OMA.P_mo_91365.inv_locallyIntegrable
  have h_lhs_int : IntegrableOn
      (fun z => ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z)
      U volume := by
    obtain ⟨RU, hRU⟩ := hU_bdd.subset_closedBall z₀
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ RU).exists_bound_of_continuousOn
      (hconv_cont.norm.rpow_const (fun _ => Or.inr hp_pos.le)).continuousOn
    refine IntegrableOn.of_bound hU_fin
      (((hconv_cont.norm.rpow_const (fun _ => Or.inr hp_pos.le)).measurable.mul
        hw_meas).aestronglyMeasurable.restrict)
      M ?_
    refine (ae_restrict_iff' hU_open.measurableSet).mpr (ae_of_all _ fun z hzU => ?_)
    have hnn : 0 ≤ ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_pos z).le
    rw [Real.norm_of_nonneg hnn]
    have hMz := hM z (hRU hzU)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hMz
    calc ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z
        ≤ M * w z := by gcongr
      _ ≤ M * 1 := by
        have hM0 : 0 ≤ M := (Real.rpow_nonneg (norm_nonneg _) _).trans hMz
        exact mul_le_mul_of_nonneg_left (hw_le z) hM0
      _ = M := mul_one M
  have hconv_lower : ∀ z ∈ B₁, c₁ * r ^ 2 ≤
      ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ := by
    intro z hzB
    have hz_norm_lo : 3 * δ / 2 < ‖z - z₀‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hzB
      have h1 := norm_sub_norm_le ((2 * δ : ℝ) : ℂ) (z₀ + ((2 * δ : ℝ) : ℂ) - z)
      have heq : ((2 * δ : ℝ) : ℂ) - (z₀ + ((2 * δ : ℝ) : ℂ) - z) = z - z₀ := by ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev] at h1
      linarith
    have hz_re_lo : 3 * δ / 2 < (z - z₀).re := by
      rw [Metric.mem_ball, dist_eq_norm] at hzB
      have hre : -(δ / 2) < (z - (z₀ + ((2 * δ : ℝ) : ℂ))).re := by
        have h1 := Complex.abs_re_le_norm (z - (z₀ + ((2 * δ : ℝ) : ℂ)))
        linarith [(abs_lt.mp (h1.trans_lt hzB)).1]
      have hsub : (z - z₀).re = (z - (z₀ + ((2 * δ : ℝ) : ℂ))).re + 2 * δ := by
        simp [Complex.sub_re, Complex.add_re]
        ring
      linarith
    have hz_norm_hi : ‖z - z₀‖ < 5 * δ / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hzB
      calc ‖z - z₀‖ = ‖(z - (z₀ + ((2 * δ : ℝ) : ℂ))) + ((2 * δ : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (z₀ + ((2 * δ : ℝ) : ℂ))‖ + ‖((2 * δ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ < δ / 2 + 2 * δ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        _ = 5 * δ / 2 := by ring
    have h_int_conv : Integrable (fun y => f y * g (z - y)) volume := by
      have hsupp_sub : Function.support (fun y => f y * g (z - y)) ⊆ Metric.closedBall cr (r / 4) := by
        intro y hy
        rw [Function.mem_support] at hy
        exact htsupp_cb (subset_closure (Function.mem_support.mpr (left_ne_zero_of_mul hy)))
      rw [← integrableOn_iff_integrable_of_support_subset hsupp_sub]
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall cr (r / 4)) ?_
      refine hf_cd.continuous.continuousOn.mul ?_
      refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_
      intro y hy h0
      have hyδ : ‖y - z₀‖ < δ := by
        have := hcb_ballδ hy
        rwa [Metric.mem_ball, dist_eq_norm] at this
      have hzy : ‖z - y‖ = 0 := by rw [h0, norm_zero]
      have hge : δ / 2 < ‖z - y‖ := by
        have htri := norm_sub_norm_le (z - z₀) (y - z₀)
        have heq : (z - z₀) - (y - z₀) = z - y := by ring
        rw [heq] at htri
        linarith
      linarith
    have h_re_eq : (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z).re =
        ∫ y, (f y * g (z - y)).re ∂volume := by
      rw [MeasureTheory.convolution_mul]
      simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm h_int_conv).symm
    have h_int_φ : Integrable (fun y => φ ((r : ℂ)⁻¹ * (y - cr))) volume := by
      have hsupp_φ : Function.support (fun y => φ ((r : ℂ)⁻¹ * (y - cr))) ⊆ Metric.closedBall cr (r / 4) := by
        intro y hy
        exact htsupp_cb (subset_closure (by simpa [f, Function.mem_support] using hy))
      rw [← integrableOn_iff_integrable_of_support_subset hsupp_φ]
      exact (φ.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact
        (isCompact_closedBall cr (r / 4))
    have h_pt_re : ∀ y : ℂ,
        (2 / (49 * δ)) * φ ((r : ℂ)⁻¹ * (y - cr)) ≤ (f y * g (z - y)).re := by
      intro y
      by_cases hy : y ∈ Metric.ball cr (r / 4)
      · have hyδ : ‖y - z₀‖ < δ := by
          have := hcb_ballδ (Metric.ball_subset_closedBall hy)
          rwa [Metric.mem_ball, dist_eq_norm] at this
        have hy_re : (y - z₀).re < δ := (Complex.re_le_norm (y - z₀)).trans_lt hyδ
        have hzy_re : δ / 2 < (z - y).re := by
          have hsub : (z - y).re = (z - z₀).re - (y - z₀).re := by
            simp [Complex.sub_re]
          linarith
        have hzy_norm : ‖z - y‖ < 7 * δ / 2 := by
          calc ‖z - y‖ = ‖(z - z₀) - (y - z₀)‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖y - z₀‖ := norm_sub_le _ _
            _ < 5 * δ / 2 + δ := by linarith
            _ = 7 * δ / 2 := by ring
        have hzy_pos : 0 < ‖z - y‖ := by
          have := (Complex.re_le_norm (z - y))
          linarith
        have hinv_re : 2 / (49 * δ) ≤ (g (z - y)).re := by
          dsimp only [g]
          rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
          have hden : ‖z - y‖ ^ 2 ≤ (7 * δ / 2) ^ 2 := by gcongr
          calc 2 / (49 * δ) = (δ / 2) / (7 * δ / 2) ^ 2 := by field_simp; ring
            _ ≤ (z - y).re / (7 * δ / 2) ^ 2 := by gcongr
            _ ≤ (z - y).re / ‖z - y‖ ^ 2 := by
              exact div_le_div_of_nonneg_left (by linarith) (pow_pos hzy_pos 2) hden
        have hmul_re : (f y * g (z - y)).re = φ ((r : ℂ)⁻¹ * (y - cr)) * (g (z - y)).re := by
          simp [f, Complex.mul_re]
        rw [hmul_re, mul_comm (2 / (49 * δ)) _]
        exact mul_le_mul_of_nonneg_left hinv_re φ.nonneg
      · have hf0 : f y = 0 := Function.notMem_support.mp (fun h => hy (hf_supp h))
        have hφ0 : φ ((r : ℂ)⁻¹ * (y - cr)) = 0 := by simpa [f] using hf0
        simp [hf0, hφ0]
    have h_φ_ball : (Real.pi / 64) * r ^ 2 ≤ ∫ y, φ ((r : ℂ)⁻¹ * (y - cr)) ∂volume := by
      have h_int_ind : Integrable (Set.indicator (Metric.ball cr (r / 8)) (fun _ => (1 : ℝ))) volume :=
        (integrableOn_const (by
          rw [Complex.volume_ball]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            ENNReal.coe_ne_top)).integrable_indicator measurableSet_ball
      have h_pt_φ : ∀ y : ℂ,
          Set.indicator (Metric.ball cr (r / 8)) (fun _ => (1 : ℝ)) y ≤ φ ((r : ℂ)⁻¹ * (y - cr)) := by
        intro y
        by_cases hy : y ∈ Metric.ball cr (r / 8)
        · rw [Set.indicator_of_mem hy]
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hmem : (r : ℂ)⁻¹ * (y - cr) ∈ Metric.closedBall (0 : ℂ) (1 / 8) := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hr_pos.le]
            calc r⁻¹ * ‖y - cr‖ ≤ r⁻¹ * (r / 8) := by gcongr
              _ = 1 / 8 := by field_simp
          exact le_of_eq (φ.one_of_mem_closedBall hmem).symm
        · rw [Set.indicator_of_notMem hy]
          exact φ.nonneg
      calc (Real.pi / 64) * r ^ 2 = volume.real (Metric.ball cr (r / 8)) := by
            rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul,
              ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
              NNReal.coe_real_pi]
            ring
        _ = ∫ y, Set.indicator (Metric.ball cr (r / 8)) (fun _ => (1 : ℝ)) y ∂volume := by
            rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ y, φ ((r : ℂ)⁻¹ * (y - cr)) ∂volume := integral_mono h_int_ind h_int_φ h_pt_φ
    calc c₁ * r ^ 2 = (2 / (49 * δ)) * ((Real.pi / 64) * r ^ 2) := by dsimp only [c₁]; ring
      _ ≤ (2 / (49 * δ)) * ∫ y, φ ((r : ℂ)⁻¹ * (y - cr)) ∂volume := by gcongr
      _ = ∫ y, (2 / (49 * δ)) * φ ((r : ℂ)⁻¹ * (y - cr)) ∂volume := (integral_const_mul _ _).symm
      _ ≤ ∫ y, (f y * g (z - y)).re ∂volume :=
          integral_mono (h_int_φ.const_mul _) (Complex.reCLM.integrable_comp h_int_conv) h_pt_re
      _ = (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z).re := h_re_eq.symm
      _ ≤ ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ := Complex.re_le_norm _
  have h_lhs_ge : A * r ^ (2 * p) ≤
      ∫ z in U, ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z := by
    have h_const_int : IntegrableOn (fun _ : ℂ => (c₁ * r ^ 2) ^ p * Real.exp (-2 / (3 * δ))) B₁ volume :=
      integrableOn_const (hs := by
        rw [Complex.volume_ball]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
    have h_pt_lhs : ∀ z ∈ B₁,
        (c₁ * r ^ 2) ^ p * Real.exp (-2 / (3 * δ)) ≤
          ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z := by
      intro z hzB
      have hc_nn : 0 ≤ c₁ * r ^ 2 := by positivity
      have hconv_p : (c₁ * r ^ 2) ^ p ≤
          ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p :=
        Real.rpow_le_rpow hc_nn (hconv_lower z hzB) hp_pos.le
      exact mul_le_mul hconv_p (hw_B₁ z hzB) (Real.exp_pos _).le
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc A * r ^ (2 * p)
        = (c₁ ^ p * (r ^ 2) ^ p * Real.exp (-2 / (3 * δ))) * volume.real B₁ := by
          dsimp only [A]
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat, mul_comm (2 : ℝ) p]
          ring
      _ = ((c₁ * r ^ 2) ^ p * Real.exp (-2 / (3 * δ))) * volume.real B₁ := by
          rw [Real.mul_rpow hc₁.le (sq_nonneg r)]
      _ = ∫ _ in B₁, (c₁ * r ^ 2) ^ p * Real.exp (-2 / (3 * δ)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in B₁, ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z :=
          setIntegral_mono_on h_const_int (h_lhs_int.mono_set hB₁_sub) measurableSet_ball h_pt_lhs
      _ ≤ ∫ z in U, ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z :=
          setIntegral_mono_set h_lhs_int
            (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_pos z).le)
            hB₁_sub.eventuallyLE
  have h_strict : C * ∫ z in U, ‖f z‖ ^ p * w z <
      ∫ z in U, ‖MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume z‖ ^ p * w z := by
    have hrhs_nn : 0 ≤ ∫ z in U, ‖f z‖ ^ p * w z :=
      setIntegral_nonneg hU_open.measurableSet fun z _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_pos z).le
    have hC_step : C * ∫ z in U, ‖f z‖ ^ p * w z ≤
        Krhs * r ^ 2 * Real.exp (-4 / (5 * r)) := by
      calc C * ∫ z in U, ‖f z‖ ^ p * w z
          ≤ max 0 C * ∫ z in U, ‖f z‖ ^ p * w z :=
            mul_le_mul_of_nonneg_right (le_max_right 0 C) hrhs_nn
        _ ≤ max 0 C * ((Real.pi / 16) * r ^ 2 * Real.exp (-4 / (5 * r))) :=
            mul_le_mul_of_nonneg_left h_rhs_le (le_max_left 0 C)
        _ = Krhs * r ^ 2 * Real.exp (-4 / (5 * r)) := by dsimp only [Krhs]; ring
    have h_strict_r : Krhs * r ^ 2 * Real.exp (-4 / (5 * r)) < A * r ^ (2 * p) := by
      have hexp_pos : 0 < Real.exp (4 / (5 * r)) := Real.exp_pos _
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hpow : r ^ (2 * p) = r ^ 2 * r ^ (2 * p - 2) := by
        have h1 : (2 : ℝ) * p = (2 : ℝ) + (2 * p - 2) := by ring
        nth_rw 1 [h1]
        rw [Real.rpow_add hr_pos, Real.rpow_two]
      rw [hpow]
      have hmul : Krhs * r ^ 2 * Real.exp (-4 / (5 * r)) * Real.exp (4 / (5 * r)) <
          A * (r ^ 2 * r ^ (2 * p - 2)) * Real.exp (4 / (5 * r)) := by
        calc Krhs * r ^ 2 * Real.exp (-4 / (5 * r)) * Real.exp (4 / (5 * r))
            = Krhs * r ^ 2 * (Real.exp (-4 / (5 * r)) * Real.exp (4 / (5 * r))) := by ring
          _ = Krhs * r ^ 2 := by
              rw [← Real.exp_add, show -4 / (5 * r) + 4 / (5 * r) = 0 by ring, Real.exp_zero, mul_one]
          _ < (A * r ^ (2 * p - 2) * Real.exp (4 / (5 * r))) * r ^ 2 :=
              mul_lt_mul_of_pos_right hr_ineq hr2_pos
          _ = A * (r ^ 2 * r ^ (2 * p - 2)) * Real.exp (4 / (5 * r)) := by ring
      exact lt_of_mul_lt_mul_right hmul hexp_pos.le
    exact hC_step.trans_lt (h_strict_r.trans_le h_lhs_ge)
  exact ⟨f, hf_cd, hf_cs, htsupp_U, h_strict⟩

