import OMAStatements.S_oeis_a245637

open MeasureTheory Set Filter Topology

private lemma continuousOn_inv_rpow : ContinuousOn (fun u : ℝ => 1 / u ^ u) (Ici 1) := by
  refine ContinuousOn.div continuousOn_const ?_ (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu) u))
  exact continuousOn_id.rpow continuousOn_id (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hu)))

private lemma continuousOn_log_div_rpow : ContinuousOn (fun u : ℝ => Real.log u / u ^ u) (Ici 1) := by
  refine ContinuousOn.div ?_ ?_ (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu) u))
  · exact Real.continuousOn_log.mono (fun u hu => ne_of_gt (lt_of_lt_of_le zero_lt_one hu))
  · exact continuousOn_id.rpow continuousOn_id (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hu)))

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  have h3 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos 1]

private lemma inv_rpow_le_exp_neg_two {u : ℝ} (hu : 8 ≤ u) : 1 / u ^ u ≤ Real.exp (-2 * u) := by
  have hu0 : 0 < u := by linarith
  have hlog : 2 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [exp_two_lt_eight]
  rw [Real.rpow_def_of_pos hu0, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  nlinarith

private lemma integrableOn_inv_rpow : IntegrableOn (fun u : ℝ => 1 / u ^ u) (Ici 1) := by
  have hsub : Ici (1 : ℝ) ⊆ Icc 1 8 ∪ Ioi 8 := by
    intro u hu
    rcases le_or_gt u 8 with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr h
  refine (IntegrableOn.union ?_ ?_).mono_set hsub
  · exact (continuousOn_inv_rpow.mono (fun u hu => hu.1)).integrableOn_Icc
  · have hexp : IntegrableOn (fun u : ℝ => Real.exp ((-2 : ℝ) * u)) (Ioi 8) :=
      integrableOn_exp_mul_Ioi (by norm_num) 8
    refine hexp.mono' ?_ ?_
    · exact (continuousOn_inv_rpow.mono (fun u (hu : 8 < u) => (by linarith : (1 : ℝ) ≤ u))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu8 : 8 ≤ u := le_of_lt hu
      have hpos : 0 ≤ 1 / u ^ u := by positivity
      rw [Real.norm_of_nonneg hpos]
      exact inv_rpow_le_exp_neg_two hu8

private lemma integrableOn_log_div_rpow : IntegrableOn (fun u : ℝ => Real.log u / u ^ u) (Ici 1) := by
  have hsub : Ici (1 : ℝ) ⊆ Icc 1 8 ∪ Ioi 8 := by
    intro u hu
    rcases le_or_gt u 8 with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr h
  refine (IntegrableOn.union ?_ ?_).mono_set hsub
  · exact (continuousOn_log_div_rpow.mono (fun u hu => hu.1)).integrableOn_Icc
  · have hexp : IntegrableOn (fun u : ℝ => Real.exp ((-1 : ℝ) * u)) (Ioi 8) :=
      integrableOn_exp_mul_Ioi (by norm_num) 8
    refine hexp.mono' ?_ ?_
    · exact (continuousOn_log_div_rpow.mono (fun u (hu : 8 < u) => (by linarith : (1 : ℝ) ≤ u))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu8 : 8 ≤ u := le_of_lt hu
      have hu1 : 1 ≤ u := by linarith
      have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
      have hpos : 0 ≤ Real.log u / u ^ u := by positivity
      rw [Real.norm_of_nonneg hpos]
      have h1 : Real.log u / u ^ u = Real.log u * (1 / u ^ u) := by ring
      rw [h1]
      have h2 : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have h3 : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
      calc Real.log u * (1 / u ^ u)
          ≤ Real.exp u * Real.exp (-2 * u) := by
            gcongr
            · exact le_trans h2 h3
            · exact inv_rpow_le_exp_neg_two hu8
        _ = Real.exp (-1 * u) := by rw [← Real.exp_add]; congr 1; ring

private lemma hasDerivAt_neg_inv_rpow {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => -(1 / t ^ t)) ((1 + Real.log u) / u ^ u) u := by
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-(1 + Real.log u)) u := by
    have ha : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
    have hb : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (ne_of_gt hu)
    refine (ha.mul hb).congr_deriv ?_
    rw [neg_mul, one_mul, neg_mul, mul_inv_cancel₀ (ne_of_gt hu)]
    ring
  have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-t * Real.log t))
      (-(Real.exp (-u * Real.log u) * -(1 + Real.log u))) u := (h1.exp).neg
  have heq : (fun t : ℝ => -(1 / t ^ t)) =ᶠ[𝓝 u] (fun t : ℝ => -Real.exp (-t * Real.log t)) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    rw [one_div, Real.rpow_def_of_pos ht, ← Real.exp_neg]
    congr 2
    ring
  refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.rpow_def_of_pos hu, div_eq_mul_inv, ← Real.exp_neg]
  have : -u * Real.log u = -(Real.log u * u) := by ring
  rw [this]
  ring

private lemma tendsto_neg_inv_rpow : Tendsto (fun u : ℝ => -(1 / u ^ u)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => -2 * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    exact Real.tendsto_exp_atBot.comp this
  have h1 : Tendsto (fun u : ℝ => 1 / u ^ u) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (8 : ℝ)] with u hu
      have : 0 < u := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop (8 : ℝ)] with u hu
      exact inv_rpow_le_exp_neg_two hu
  simpa using h1.neg

private lemma integral_sum_eq_one :
    (∫ u in Ici (1 : ℝ), 1 / u ^ u) + (∫ u in Ici (1 : ℝ), Real.log u / u ^ u) = 1 := by
  rw [← integral_add integrableOn_inv_rpow integrableOn_log_div_rpow]
  have hfun : (fun u : ℝ => 1 / u ^ u + Real.log u / u ^ u) = (fun u : ℝ => (1 + Real.log u) / u ^ u) := by
    ext u; ring
  rw [hfun, integral_Ici_eq_integral_Ioi]
  have hint : IntegrableOn (fun u : ℝ => (1 + Real.log u) / u ^ u) (Ioi 1) := by
    rw [← hfun]
    exact (integrableOn_inv_rpow.add integrableOn_log_div_rpow).mono_set Ioi_subset_Ici_self
  have hcont : ContinuousOn (fun t : ℝ => -(1 / t ^ t)) (Ici 1) := continuousOn_inv_rpow.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont 1 (mem_Ici.mpr (le_refl 1)))
    (fun x hx => hasDerivAt_neg_inv_rpow (lt_trans zero_lt_one hx)) hint tendsto_neg_inv_rpow
  rw [hftc]
  norm_num

private lemma inner_integral_eq {x : ℝ} (hx : 1 ≤ x) :
    ∫ y in Ici (1 : ℝ), 1 / (x * y) ^ (x * y) = x⁻¹ * ∫ u in Ici x, 1 / u ^ u := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => 1 / u ^ u) (1 : ℝ) hx0
  simpa [mul_one, smul_eq_mul] using h

private lemma double_integral_eq :
    ∫ x in Ici (1 : ℝ), ∫ y in Ici (1 : ℝ), 1 / (x * y) ^ (x * y) =
      ∫ u in Ici (1 : ℝ), Real.log u / u ^ u := by
  let g : ℝ → ℝ → ℝ := fun x u => if x ≤ u then x⁻¹ * (1 / u ^ u) else 0
  have hstep1 : ∫ x in Ici (1 : ℝ), ∫ y in Ici (1 : ℝ), 1 / (x * y) ^ (x * y) =
      ∫ x in Ici (1 : ℝ), ∫ u in Ici (1 : ℝ), g x u := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    rw [inner_integral_eq hx, ← integral_const_mul]
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
    congr 1
    ext u
    simp only [g, indicator, mem_Ici] at hx ⊢
    split_ifs <;> linarith
  rw [hstep1]
  let μ : Measure ℝ := volume.restrict (Ici (1 : ℝ))
  have hmeas_g : Measurable (Function.uncurry g) := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
    exact (measurable_fst.inv).mul (measurable_const.div (measurable_snd.pow measurable_snd))
  have hinner_u : ∀ u ∈ Ici (1 : ℝ), ∫ x, g x u ∂μ = Real.log u / u ^ u := by
    intro u hu
    have h1 : ∫ x, g x u ∂μ = ∫ x in Icc (1 : ℝ) u, x⁻¹ * (1 / u ^ u) := by
      change ∫ x in Ici (1 : ℝ), g x u = _
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1
      ext x
      simp only [g, indicator, mem_Ici, mem_Icc]
      split_ifs <;> simp_all
    rw [h1, integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
    rw [integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hu)]
    simp [div_eq_mul_inv]
  have hint_prod : Integrable (Function.uncurry g) (μ.prod μ) := by
    rw [integrable_prod_iff' hmeas_g.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      have hcont : ContinuousOn (fun x : ℝ => x⁻¹ * (1 / u ^ u)) (Icc 1 u) :=
        (continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).mul continuousOn_const
      have hint_icc : IntegrableOn (fun x : ℝ => x⁻¹ * (1 / u ^ u)) (Icc 1 u) := hcont.integrableOn_Icc
      have hind : IntegrableOn ((Icc (1 : ℝ) u).indicator (fun x => x⁻¹ * (1 / u ^ u))) (Ici 1) := by
        rw [integrableOn_indicator_iff measurableSet_Icc]
        exact hint_icc.mono_set inter_subset_left
      refine hind.congr_fun (fun x hx => ?_) measurableSet_Ici
      simp only [Function.uncurry, g, indicator, mem_Icc, mem_Ici] at hx ⊢
      split_ifs with h1 h2 <;> simp_all
    · refine integrableOn_log_div_rpow.congr_fun (fun u hu => ?_) measurableSet_Ici
      have hnonneg : ∀ x ∈ Ici (1 : ℝ), ‖g x u‖ = g x u := by
        intro x hx
        have hge : 0 ≤ g x u := by
          dsimp only [g]
          split_ifs
          · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
            have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
            positivity
          · exact le_refl 0
        exact Real.norm_of_nonneg hge
      dsimp only
      rw [← hinner_u u hu]
      exact (setIntegral_congr_fun measurableSet_Ici hnonneg).symm
  have hswap := integral_integral_swap hint_prod
  change ∫ x, ∫ u, g x u ∂μ ∂μ = _
  rw [hswap]
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => hinner_u u hu

theorem OMA.solution : type_of% @OMA.S_oeis_a245637.main := by
  have h1 := integral_sum_eq_one
  have h2 := double_integral_eq
  linarith
