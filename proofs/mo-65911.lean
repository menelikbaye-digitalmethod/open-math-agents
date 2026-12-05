import OMAStatements.S_mo_65911

open Complex MeasureTheory Metric Real Set Topology InnerProductSpace

private lemma exp_theta_I_inj_Ioo {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (2 * π))
    (hθ' : θ' ∈ Icc 0 (2 * π)) (heq : cexp (θ * I) = cexp (θ' * I)) : θ = θ' := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  have him : θ = θ' + k * (2 * π) := by
    have h := congrArg Complex.im hk
    simpa [mul_comm I] using h
  have h1 : -(1 : ℝ) < k := by nlinarith [pi_pos, hθ.1, hθ.2, hθ'.1, hθ'.2]
  have h2 : (k : ℝ) < 1 := by nlinarith [pi_pos, hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hk0 : k = 0 := by
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
  exact him

private lemma onePoint_frontier_ball_zero_one :
    frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' sphere 0 1 := by
  have h_cl : closure ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' closedBall 0 1 := by
    have hc : IsClosed ((OnePoint.some : ℂ → OnePoint ℂ) '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.isOpenEmbedding_coe.continuous).isClosed
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal (image_mono ball_subset_closedBall) hc
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact image_closure_subset_closure_image OnePoint.isOpenEmbedding_coe.continuous
  have h_open : IsOpen ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  rw [frontier, h_cl, h_open.interior_eq]
  ext x
  simp only [mem_sdiff, mem_image, mem_closedBall, mem_ball, mem_sphere]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, le_antisymm hz ?_, rfl⟩
    by_contra! hlt
    exact hnot ⟨z, hlt, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.le, rfl⟩, ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    have hzw : w = z := Option.some.inj hw_eq
    subst hzw
    linarith [hw, hz]

private lemma comap_some_nhdsWithin_ball (w : ℂ) :
    Filter.comap (OnePoint.some : ℂ → OnePoint ℂ)
      (nhdsWithin (OnePoint.some w) ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1)) =
      nhdsWithin w (ball 0 1) := by
  have h_pre : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹'
      ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1) = ball 0 1 :=
    preimage_image_eq _ (fun _ _ h => Option.some.inj h)
  rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    ← OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap, h_pre]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65911.main) := by
  intro hmain
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ
  let V : Set ℝ := ⋃ n : ℕ, ball (q n) ((1 / 2 : ℝ) ^ (n + 2))
  have hV_open : IsOpen V := isOpen_iUnion (fun _ => isOpen_ball)
  have hV_dense : Dense V := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hq x r hr
    exact ⟨q n, by simpa [mem_ball, dist_comm] using hn,
      mem_iUnion.2 ⟨n, mem_ball_self (by positivity)⟩⟩
  let S : Set ℝ := V ∩ Ioo 0 (2 * π)
  have hS_open : IsOpen S := hV_open.inter isOpen_Ioo
  let K : Set ℝ := Icc 0 (2 * π) \ S
  have hK_compact : IsCompact K := isCompact_Icc.diff hS_open
  let K_c : Set ℂ := circleMap 0 1 '' K
  have hK_c_compact : IsCompact K_c := hK_compact.image (continuous_circleMap 0 1)
  have hK_c_meas : MeasurableSet K_c := hK_c_compact.isClosed.measurableSet
  let g : ℂ → ℝ := K_c.indicator (fun _ => 1)
  have hg_meas : Measurable g := measurable_const.indicator hK_c_meas
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have hg_le_one : ∀ z, g z ≤ 1 := fun z => indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) z
  let G : ℂ → ℂ := fun z => (g z : ℂ)
  have hG_int : CircleIntegrable G 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
    · exact (Complex.continuous_ofReal.measurable.comp
        (hg_meas.comp (continuous_circleMap 0 1).measurable)).aestronglyMeasurable
    · filter_upwards with θ
      rw [Complex.norm_real, Real.norm_of_nonneg (hg_nonneg _)]
      exact hg_le_one _
  have hg_int : CircleIntegrable g 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
    · exact (hg_meas.comp (continuous_circleMap 0 1).measurable).aestronglyMeasurable
    · filter_upwards with θ
      rw [Real.norm_of_nonneg (hg_nonneg _)]
      exact hg_le_one _
  let F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • G ζ) 0 1
  let u : ℂ → ℝ := fun w => (F w).re
  have hF_analytic : AnalyticOnNhd ℂ F (ball 0 1) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hG_int
  have hu_harm : HarmonicOnNhd u (ball 0 1) :=
    fun w hw => (hF_analytic w hw).harmonicAt_re
  have hu_eq : ∀ w ∈ ball 0 1,
      u w = Real.circleAverage (fun ζ => poissonKernel 0 w ζ * g ζ) 0 1 := by
    intro w hw
    have hint : CircleIntegrable (herglotzRieszKernel 0 w • G) 0 1 :=
      hG_int.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere hw)
    dsimp [u, F]
    have hcomp := Complex.reCLM.circleAverage_comp_comm hint
    rw [← Complex.reCLM_apply]
    change Complex.reCLM (Real.circleAverage (herglotzRieszKernel 0 w • G) 0 1) = _
    rw [← hcomp]
    refine Real.circleAverage_congr_sphere (fun ζ _ => ?_)
    simp only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply, smul_eq_mul,
      G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      poissonKernel_eq_re_herglotzRieszKernel]
  have hpk_nonneg : ∀ w ∈ ball (0 : ℂ) 1, ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ poissonKernel 0 w ζ := by
    intro w hw ζ hζ
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply]
    have hle := le_re_herglotzRieszKernel hζ hw
    have hw_lt : ‖w - 0‖ < 1 := mem_ball_iff_norm.1 hw
    have hpos : (0 : ℝ) ≤ (1 - ‖w - 0‖) / (1 + ‖w - 0‖) := by
      apply div_nonneg <;> linarith [norm_nonneg (w - 0)]
    simpa [herglotzRieszKernel_def] using hpos.trans hle
  have hu_bounds : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ u w ∧ u w ≤ 1 := by
    intro w hw
    rw [hu_eq w hw]
    have h_cont_re : ContinuousOn (fun ζ => (herglotzRieszKernel 0 w ζ).re) (sphere 0 |1|) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)
    have hint_pk : CircleIntegrable (fun ζ => poissonKernel 0 w ζ) 0 1 := by
      simpa [poissonKernel_eq_re_herglotzRieszKernel] using h_cont_re.circleIntegrable'
    have hint_prod : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * g ζ) 0 1 := by
      have := hg_int.continuousOn_smul h_cont_re
      change CircleIntegrable (fun ζ => poissonKernel 0 w ζ * g ζ) 0 1
      convert this using 1
      ext ζ
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    refine ⟨?_, ?_⟩
    · refine Real.circleAverage_nonneg_of_nonneg (fun ζ hζ => ?_)
      simp only [abs_one] at hζ
      exact mul_nonneg (hpk_nonneg w hw ζ hζ) (hg_nonneg ζ)
    · have h1 : Real.circleAverage (fun ζ => poissonKernel 0 w ζ) 0 1 = 1 := by
        have hh : HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (closedBall 0 1) :=
          harmonicOnNhd_const (c := (1 : ℝ)) (s := closedBall 0 1)
        have hpa := hh.circleAverage_poissonKernel_smul hw
        simpa [Pi.smul_def, Pi.mul_def, smul_eq_mul, mul_one] using hpa
      calc Real.circleAverage (fun ζ => poissonKernel 0 w ζ * g ζ) 0 1
        _ ≤ Real.circleAverage (fun ζ => poissonKernel 0 w ζ) 0 1 := by
            refine Real.circleAverage_mono hint_prod hint_pk (fun ζ hζ => ?_)
            simp only [abs_one] at hζ
            exact mul_le_of_le_one_right (hpk_nonneg w hw ζ hζ) (hg_le_one ζ)
        _ = 1 := h1
  have hu_bounded : Bornology.IsBounded (u '' ball 0 1) := by
    refine isBounded_Icc (0 : ℝ) 1 |>.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hu_bounds w hw
  have hu_zero_pos : 0 < u 0 := by
    rw [hu_eq 0 (mem_ball_self one_pos)]
    have hpk0 : ∀ ζ ∈ sphere (0 : ℂ) 1, poissonKernel 0 0 ζ = 1 := by
      intro ζ hζ
      simp only [poissonKernel_def, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      have hn : ‖ζ‖ = 1 := by simpa using hζ
      rw [hn, one_pow, div_one]
    have h_avg : Real.circleAverage (fun ζ => poissonKernel 0 0 ζ * g ζ) 0 1 =
        Real.circleAverage g 0 1 := by
      refine Real.circleAverage_congr_sphere (fun ζ hζ => ?_)
      simp only [abs_one] at hζ
      rw [hpk0 ζ hζ, one_mul]
    rw [h_avg, Real.circleAverage_def, smul_eq_mul]
    have hV_vol : volume V ≤ 1 := by
      calc volume V
        _ ≤ ∑' n : ℕ, volume (ball (q n) ((1 / 2 : ℝ) ^ (n + 2))) := measure_iUnion_le _
        _ = ∑' n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n + 2)) := by
            congr 1; ext n; rw [Real.volume_ball]
        _ = ∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 1) := by
            congr 1; ext n
            have h2 : (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by ring
            rw [h2, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
              ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        _ = 1 := by
            simp_rw [pow_succ', one_div]
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
            exact ENNReal.inv_mul_cancel (by simp) (by simp)
    have h_ind_int : IntervalIntegrable (fun θ => 1 - V.indicator (fun _ => (1 : ℝ)) θ)
        volume 0 (2 * π) := by
      refine intervalIntegrable_const.sub ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
      refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
      · exact (measurable_const.indicator hV_open.measurableSet).aestronglyMeasurable
      · filter_upwards with θ
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) θ)]
        exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) θ
    have h_le_g : ∀ θ ∈ Ioo 0 (2 * π),
        1 - V.indicator (fun _ => (1 : ℝ)) θ ≤ g (circleMap 0 1 θ) := by
      intro θ hθ
      by_cases hθV : θ ∈ V
      · simp [hθV, hg_nonneg]
      · have hθS : θ ∉ S := fun h => hθV h.1
        have hθK : θ ∈ K := ⟨Ioo_subset_Icc_self hθ, hθS⟩
        have hmem : circleMap 0 1 θ ∈ K_c := ⟨θ, hθK, rfl⟩
        have hg1 : g (circleMap 0 1 θ) = 1 := indicator_of_mem hmem _
        simp [hθV, hg1]
    have h_int_ge : 2 * π - 1 ≤ ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 1 θ) := by
      have h1 := intervalIntegral.integral_mono_on_of_le_Ioo two_pi_pos.le h_ind_int hg_int h_le_g
      have h2 : ∫ θ in (0 : ℝ)..2 * π, (1 - V.indicator (fun _ => (1 : ℝ)) θ) =
          (2 * π : ℝ) - ∫ θ in (0 : ℝ)..2 * π, V.indicator (fun _ => (1 : ℝ)) θ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const ?_,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
        refine IntegrableOn.of_bound measure_Ioc_lt_top
          (measurable_const.indicator hV_open.measurableSet).aestronglyMeasurable 1 ?_
        filter_upwards with θ
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) θ)]
        exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) θ
      have h3 : ∫ θ in (0 : ℝ)..2 * π, V.indicator (fun _ => (1 : ℝ)) θ ≤ 1 := by
        rw [intervalIntegral.integral_of_le two_pi_pos.le,
          setIntegral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        have h_le_vol : volume (Ioc 0 (2 * π) ∩ V) ≤ volume V := measure_mono inter_subset_right
        have h_fin : volume V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hV_vol
        calc volume.real (Ioc 0 (2 * π) ∩ V)
          _ ≤ volume.real V := ENNReal.toReal_mono h_fin h_le_vol
          _ ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hV_vol
          _ = 1 := by simp
      linarith
    have h_pos_num : 0 < 2 * π - 1 := by linarith [Real.pi_gt_three]
    exact mul_pos (inv_pos.2 two_pi_pos) (lt_of_lt_of_le h_pos_num h_int_ge)
  let B : Set (OnePoint ℂ) := frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1)
  let f : B → ℝ := fun _ => 0
  let D : Set B := {a : B | ∃ θ ∈ S, a.1 = OnePoint.some (circleMap 0 1 θ)}
  have hD_dense : Dense D := by
    rw [dense_iff_inter_open]
    intro U' hU'_open hU'_ne
    obtain ⟨⟨a, haB⟩, haU'⟩ := hU'_ne
    have ha_sphere : a ∈ (OnePoint.some : ℂ → OnePoint ℂ) '' sphere 0 1 := by
      rwa [← onePoint_frontier_ball_zero_one]
    obtain ⟨w, hw_sph, rfl⟩ := ha_sphere
    have hU'_emb := isOpen_induced_iff.1 hU'_open
    obtain ⟨W, hW_open, hW_eq⟩ := hU'_emb
    have hw_W : OnePoint.some w ∈ W := by
      have : (⟨OnePoint.some w, haB⟩ : B) ∈ Subtype.val ⁻¹' W := by rwa [hW_eq]
      exact this
    let W_c : Set ℂ := OnePoint.some ⁻¹' W
    have hW_c_open : IsOpen W_c := hW_open.preimage OnePoint.isOpenEmbedding_coe.continuous
    have hw_Wc : w ∈ W_c := hw_W
    let θ₀ : ℝ := w.arg
    have hθ₀_eq : circleMap 0 1 θ₀ = w := by
      have hw_norm : ‖w‖ = 1 := by simpa using hw_sph
      have harg := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul] at harg
      simpa [circleMap, θ₀] using harg
    have h_cont : Continuous (fun θ : ℝ => circleMap 0 1 θ) := continuous_circleMap 0 1
    have h_pre_open : IsOpen ((fun θ => circleMap 0 1 θ) ⁻¹' W_c) := hW_c_open.preimage h_cont
    have hS_dense_Icc : ∀ x ∈ Icc 0 (2 * π), ∀ ε > 0, ∃ y ∈ S, |y - x| < ε := by
      intro x hx ε hε
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · obtain ⟨y, hy_dist, hyV⟩ :=
          Metric.dense_iff.1 hV_dense (min ε (2 * π) / 2) (min ε (2 * π) / 2)
            (by positivity [two_pi_pos])
        rw [mem_ball, Real.dist_eq] at hy_dist
        have hy_pos : 0 < y := by linarith [abs_lt.1 hy_dist, lt_min hε two_pi_pos]
        have hy_lt : y < 2 * π := by linarith [abs_lt.1 hy_dist, min_le_right ε (2 * π)]
        have hy_eps : |y - 0| < ε := by
          rw [sub_zero, abs_of_pos hy_pos]
          linarith [abs_lt.1 hy_dist, min_le_left ε (2 * π)]
        exact ⟨y, ⟨hyV, hy_pos, hy_lt⟩, hy_eps⟩
      · rcases eq_or_lt_of_le hx.2 with rfl | hx2
        · obtain ⟨y, hy_dist, hyV⟩ :=
            Metric.dense_iff.1 hV_dense (2 * π - min ε (2 * π) / 2) (min ε (2 * π) / 2)
              (by positivity [two_pi_pos])
          rw [mem_ball, Real.dist_eq] at hy_dist
          have hy_pos : 0 < y := by linarith [abs_lt.1 hy_dist, min_le_right ε (2 * π)]
          have hy_lt : y < 2 * π := by linarith [abs_lt.1 hy_dist, lt_min hε two_pi_pos]
          have hy_eps : |y - 2 * π| < ε := by
            rw [abs_sub_comm, abs_of_pos (by linarith)]
            linarith [abs_lt.1 hy_dist, min_le_left ε (2 * π)]
          exact ⟨y, ⟨hyV, hy_pos, hy_lt⟩, hy_eps⟩
        · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 isOpen_Ioo x ⟨hx1, hx2⟩
          obtain ⟨y, hy_dist, hyV⟩ :=
            Metric.dense_iff.1 hV_dense x (min ε δ) (lt_min hε hδ_pos)
          rw [mem_ball] at hy_dist
          have hy_Ioo : y ∈ Ioo 0 (2 * π) :=
            hδ_sub (mem_ball.2 (lt_of_lt_of_le hy_dist (min_le_right _ _)))
          exact ⟨y, ⟨hyV, hy_Ioo⟩,
            by rw [← Real.dist_eq]; exact lt_of_lt_of_le hy_dist (min_le_left _ _)⟩
    -- Pick θ₁ in [0, 2π] with circleMap 0 1 θ₁ = w
    have h_periodic : ∃ θ₁ ∈ Icc 0 (2 * π), circleMap 0 1 θ₁ = w := by
      let k : ℤ := -Int.floor (θ₀ / (2 * π))
      have hk1 : (Int.floor (θ₀ / (2 * π)) : ℝ) ≤ θ₀ / (2 * π) := Int.floor_le _
      have hk2 : θ₀ / (2 * π) < (Int.floor (θ₀ / (2 * π)) : ℝ) + 1 := Int.lt_floor_add_one _
      have h_mem : (k : ℝ) * (2 * π) + θ₀ ∈ Icc 0 (2 * π) := by
        dsimp [k]
        rw [Int.cast_neg, mem_Icc]
        have h_mul1 : (Int.floor (θ₀ / (2 * π)) : ℝ) * (2 * π) ≤ θ₀ :=
          (le_div_iff₀ two_pi_pos).1 hk1
        have h_mul2 : θ₀ < ((Int.floor (θ₀ / (2 * π)) : ℝ) + 1) * (2 * π) :=
          (div_lt_iff₀ two_pi_pos).1 hk2
        constructor <;> linarith
      refine ⟨(k : ℝ) * (2 * π) + θ₀, h_mem, ?_⟩
      rw [← hθ₀_eq]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      have hexp : cexp (↑((k : ℝ) * (2 * π)) * I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨k, by push_cast; ring⟩
      rw [hexp, one_mul]
    obtain ⟨θ₁, hθ₁_Icc, hθ₁_eq⟩ := h_periodic
    have hθ₁_mem : θ₁ ∈ (fun θ => circleMap 0 1 θ) ⁻¹' W_c := by
      change circleMap 0 1 θ₁ ∈ W_c
      rwa [hθ₁_eq]
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 h_pre_open θ₁ hθ₁_mem
    obtain ⟨θ₂, hθ₂_S, hθ₂_dist⟩ := hS_dense_Icc θ₁ hθ₁_Icc ε hε_pos
    have hθ₂_Wc : circleMap 0 1 θ₂ ∈ W_c := hε_sub (by simpa [Real.dist_eq] using hθ₂_dist)
    have hθ₂_B : OnePoint.some (circleMap 0 1 θ₂) ∈ B := by
      dsimp [B]
      rw [onePoint_frontier_ball_zero_one]
      exact ⟨circleMap 0 1 θ₂, circleMap_mem_sphere (0 : ℂ) one_pos.le θ₂, rfl⟩
    have hθ₂_U' : (⟨OnePoint.some (circleMap 0 1 θ₂), hθ₂_B⟩ : B) ∈ U' := by
      rw [← hW_eq]
      exact hθ₂_Wc
    exact ⟨⟨OnePoint.some (circleMap 0 1 θ₂), hθ₂_B⟩, hθ₂_U', ⟨θ₂, hθ₂_S, rfl⟩⟩
  have hu_tendsto_D : ∀ a ∈ D,
      Filter.Tendsto u
        (Filter.comap OnePoint.some (nhdsWithin a.1 ((OnePoint.some : ℂ → OnePoint ℂ) '' ball 0 1)))
        (nhds (f a)) := by
    rintro ⟨a, haB⟩ ⟨θ₀, hθ₀_S, rfl⟩
    rw [comap_some_nhdsWithin_ball]
    dsimp [f]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hS_open θ₀ hθ₀_S
    let K_δ : Set ℝ := Icc 0 (2 * π) \ ball θ₀ δ
    have hK_δ_comp : IsCompact K_δ := isCompact_Icc.diff isOpen_ball
    let w₀ : ℂ := circleMap 0 1 θ₀
    have h_pos_dist : ∃ c > 0, ∀ θ ∈ K_δ, c ≤ ‖circleMap 0 1 θ - w₀‖ := by
      by_cases hne : K_δ.Nonempty
      · obtain ⟨θm, hθm_mem, hθm_min⟩ :=
          hK_δ_comp.exists_isMinOn hne (by fun_prop : Continuous fun θ => ‖circleMap 0 1 θ - w₀‖).continuousOn
        have hne_pt : circleMap 0 1 θm ≠ w₀ := by
          intro heq
          have h_eq := exp_theta_I_inj_Ioo hθ₀_S.2 hθm_mem.1 (by simpa [w₀, circleMap] using heq.symm)
          exact hθm_mem.2 (h_eq ▸ mem_ball_self hδ_pos)
        refine ⟨‖circleMap 0 1 θm - w₀‖, norm_pos_iff.2 (sub_ne_zero.2 hne_pt), fun θ hθ => hθm_min hθ⟩
      · exact ⟨1, one_pos, fun θ hθ => (hne ⟨θ, hθ⟩).elim⟩
    obtain ⟨c, hc_pos, hc_bound⟩ := h_pos_dist
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc2_pos : 0 < (c / 2) ^ 2 := by positivity
    have h_norm_tendsto : Filter.Tendsto (fun w : ℂ => 1 - ‖w‖ ^ 2) (nhds w₀) (nhds 0) := by
      have hw0 : ‖w₀‖ = 1 := by simp [w₀]
      simpa [hw0] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((continuous_norm.continuousAt (x := w₀)).tendsto.pow 2))
    obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ :=
      Metric.tendsto_nhds_nhds.1 h_norm_tendsto (ε * (c / 2) ^ 2) (mul_pos hε hc2_pos)
    refine ⟨min (c / 2) η₁, lt_min (half_pos hc_pos) hη₁_pos, fun w hw_ball hw_dist => ?_⟩
    have hw_c2 : dist w w₀ < c / 2 := lt_of_lt_of_le hw_dist (min_le_left _ _)
    have hw_η1 : dist w w₀ < η₁ := lt_of_lt_of_le hw_dist (min_le_right _ _)
    have h_1_sub : |1 - ‖w‖ ^ 2 - 0| < ε * (c / 2) ^ 2 := hη₁_bound hw_η1
    rw [sub_zero, abs_of_nonneg (by nlinarith [mem_ball_zero_iff.1 hw_ball, norm_nonneg w])] at h_1_sub
    have hu_bound_w : u w ≤ (1 - ‖w‖ ^ 2) / (c / 2) ^ 2 := by
      rw [hu_eq w hw_ball]
      have h_le_const : ∀ ζ ∈ sphere (0 : ℂ) |1|,
          poissonKernel 0 w ζ * g ζ ≤ (1 - ‖w‖ ^ 2) / (c / 2) ^ 2 := by
        intro ζ hζ
        by_cases hζ_K : ζ ∈ K_c
        · obtain ⟨θ, hθK, rfl⟩ := hζ_K
          have hθ_Kδ : θ ∈ K_δ := by
            refine ⟨hθK.1, fun hball => hθK.2 (hδ_sub hball)⟩
          have hc_le : c ≤ ‖circleMap 0 1 θ - w₀‖ := hc_bound θ hθ_Kδ
          have hc2_le : c / 2 ≤ ‖circleMap 0 1 θ - w‖ := by
            have htri : ‖circleMap 0 1 θ - w₀‖ ≤ ‖circleMap 0 1 θ - w‖ + ‖w - w₀‖ := by
              simpa [sub_eq_add_neg, add_assoc] using
                norm_add_le (circleMap 0 1 θ - w) (w - w₀)
            rw [← dist_eq_norm w w₀] at htri
            linarith
          have hpk_le : poissonKernel 0 w (circleMap 0 1 θ) ≤ (1 - ‖w‖ ^ 2) / (c / 2) ^ 2 := by
            rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow]
            apply div_le_div_of_nonneg_left
            · nlinarith [mem_ball_zero_iff.1 hw_ball, norm_nonneg w]
            · exact hc2_pos
            · exact pow_le_pow_left₀ (half_pos hc_pos).le hc2_le 2
          calc poissonKernel 0 w (circleMap 0 1 θ) * g (circleMap 0 1 θ)
            _ ≤ poissonKernel 0 w (circleMap 0 1 θ) * 1 := by
                apply mul_le_mul_of_nonneg_left (hg_le_one _)
                exact hpk_nonneg w hw_ball _ (circleMap_mem_sphere 0 one_pos.le θ)
            _ = poissonKernel 0 w (circleMap 0 1 θ) := mul_one _
            _ ≤ (1 - ‖w‖ ^ 2) / (c / 2) ^ 2 := hpk_le
        · have hg0 : g ζ = 0 := indicator_of_notMem hζ_K _
          rw [hg0, mul_zero]
          apply div_nonneg (by nlinarith [mem_ball_zero_iff.1 hw_ball, norm_nonneg w]) hc2_pos.le
      refine Real.circleAverage_mono_on_of_le_circle ?_ h_le_const
      have h_cont_re : ContinuousOn (fun ζ => (herglotzRieszKernel 0 w ζ).re) (sphere 0 |1|) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw_ball)
      have := hg_int.continuousOn_smul h_cont_re
      change CircleIntegrable (fun ζ => poissonKernel 0 w ζ * g ζ) 0 1
      convert this using 1
      ext ζ
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    have hu_nn : 0 ≤ u w := (hu_bounds w hw_ball).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
    calc u w
      _ ≤ (1 - ‖w‖ ^ 2) / (c / 2) ^ 2 := hu_bound_w
      _ < ε := (div_lt_iff₀ hc2_pos).2 h_1_sub
  have h_all := hmain (ball 0 1) isOpen_ball
    ((convex_ball 0 1).isConnected (nonempty_ball.2 one_pos))
    u hu_harm hu_bounded f (by fun_prop) D hD_dense hu_tendsto_D
  -- By compactness of sphere 0 1 and the limit 0 on sphere 0 1, u < u 0 / 2 near sphere 0 1.
  have h_near_sph : ∀ z ∈ sphere (0 : ℂ) 1,
      ∃ δ > 0, ∀ w ∈ ball 0 1, dist w z < δ → u w < u 0 / 2 := by
    intro z hz
    have hzB : OnePoint.some z ∈ B := by
      dsimp [B]
      rw [onePoint_frontier_ball_zero_one]
      exact ⟨z, hz, rfl⟩
    have ht := h_all ⟨OnePoint.some z, hzB⟩
    rw [comap_some_nhdsWithin_ball] at ht
    dsimp [f] at ht
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (u 0 / 2) (half_pos hu_zero_pos)
    refine ⟨δ, hδ_pos, fun w hw_ball hw_dist => ?_⟩
    have := hδ_lt hw_ball hw_dist
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have h_exist_R : ∃ R ∈ Ioo (0 : ℝ) 1, ∀ w ∈ sphere (0 : ℂ) R, u w < u 0 / 2 := by
    by_contra! hno
    have hseq : ∀ n : ℕ, ∃ w : ℂ, ‖w‖ = 1 - 1 / ((n : ℝ) + 2) ∧ u 0 / 2 ≤ u w := by
      intro n
      have hRn : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      obtain ⟨w, hw_sph, hw_ge⟩ := hno (1 - 1 / ((n : ℝ) + 2)) hRn
      exact ⟨w, by simpa using hw_sph, hw_ge⟩
    choose w hw_norm hw_ge using hseq
    have hw_mem : ∀ n, w n ∈ closedBall (0 : ℂ) 1 := fun n => by
      rw [mem_closedBall_zero_iff, hw_norm n]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    obtain ⟨z, hz_cb, φ, hφ_strict, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hw_mem
    have hz_norm : ‖z‖ = 1 := by
      have h1 : Filter.Tendsto (fun n => ‖w (φ n)‖) Filter.atTop (nhds ‖z‖) :=
        continuous_norm.continuousAt.tendsto.comp hφ_tend
      have h2 : Filter.Tendsto (fun n => (1 : ℝ) - 1 / (((φ n : ℕ) : ℝ) + 2)) Filter.atTop (nhds 1) := by
        have h_inv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub (h_inv.comp hφ_strict.tendsto_atTop)
      have h_eq : (fun n => ‖w (φ n)‖) = (fun n => 1 - 1 / (((φ n : ℕ) : ℝ) + 2)) := by
        ext n; exact hw_norm (φ n)
      rw [h_eq] at h1
      exact tendsto_nhds_unique h1 h2
    have hz_sph : z ∈ sphere (0 : ℂ) 1 := by simpa using hz_norm
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := h_near_sph z hz_sph
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_tend δ hδ_pos
    have hwN_ball : w (φ N) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hw_norm]
      have : (0 : ℝ) < 1 / (((φ N : ℕ) : ℝ) + 2) := by positivity
      linarith
    have hwN_lt := hδ_prop (w (φ N)) hwN_ball (hN N le_rfl)
    linarith [hw_ge (φ N)]
  obtain ⟨R, hR_Ioo, hR_bound⟩ := h_exist_R
  have h_harm_R : HarmonicOnNhd u (closedBall 0 |R|) := by
    rw [abs_of_pos hR_Ioo.1]
    exact hu_harm.mono (closedBall_subset_ball hR_Ioo.2)
  have h_mean : Real.circleAverage u 0 R = u 0 :=
    h_harm_R.circleAverage_eq (c := 0) (R := R)
  have hu_cont_R : ContinuousOn u (closedBall 0 |R|) :=
    fun x hx => (h_harm_R x hx).1.continuousAt.continuousWithinAt
  have h_circle_int_u : CircleIntegrable u 0 R :=
    (hu_cont_R.mono sphere_subset_closedBall).circleIntegrable'
  have h_avg_lt : Real.circleAverage u 0 R ≤ u 0 / 2 := by
    refine Real.circleAverage_mono_on_of_le_circle h_circle_int_u (fun w hw => ?_)
    simp only [abs_of_pos hR_Ioo.1] at hw
    exact (hR_bound w hw).le
  linarith
