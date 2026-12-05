import OMAStatements.S_mo_273844

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_273844

private theorem approximation_bound {Ω : Type} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (X : Ω → ℝ) (ε : ℝ)
    (hm : m ≤ m₀) (hX : Integrable X μ) (hε : 0 < ε) :
    μ.real {x | ε < ‖(μ[X | m]) x - X x‖} ≤ 2 * @approximationError Ω m₀ μ m X / ε := by
  let E := μ[X | m]
  let P := μ.real {x | ε < ‖E x - X x‖}
  have hE : Integrable E μ := integrable_condExp
  have hMarkov : ε*P ≤ ∫ x, ‖E x-X x‖ ∂μ := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hε.le)
      (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _))
        (hE.sub hX).norm ε)
    intro x hx
    change ε < ‖E x - X x‖ at hx
    exact hx.le
  have hD (g : Ω → ℝ) (hgm : StronglyMeasurable[m] g) (hg : Integrable g μ) :
      ε*P ≤ 2 * ∫ x, ‖X x-g x‖ ∂μ := by
    have H := condExp_of_stronglyMeasurable hm hgm hg
    have hSub : μ[X-g | m] =ᵐ[μ] E-g :=
      (condExp_sub hX hg m).trans (Eventually.of_forall (fun x ↦ by rw [H]))
    have hContr := integral_norm_condExp_le (μ := μ) (m := m) (X-g)
    have hNorm : (fun x ↦ ‖(μ[X-g | m]) x‖) =ᵐ[μ] (fun x ↦ ‖E x-g x‖) :=
      hSub.mono (fun x hx ↦ congrArg norm hx)
    rw [integral_congr_ae hNorm] at hContr
    calc
      ε*P ≤ ∫ x, ‖E x-X x‖ ∂μ := hMarkov
      _ ≤ ∫ x, (‖E x-g x‖ + ‖X x-g x‖) ∂μ := by
        apply integral_mono (hE.sub hX).norm ((hE.sub hg).norm.add (hX.sub hg).norm)
        intro x
        change ‖E x - X x‖ ≤ ‖E x - g x‖ + ‖X x - g x‖
        rw [show E x-X x = (E x-g x)-(X x-g x) by ring]
        exact norm_sub_le _ _
      _ = (∫ x, ‖E x-g x‖ ∂μ) + ∫ x, ‖X x-g x‖ ∂μ :=
        integral_add (hE.sub hg).norm (hX.sub hg).norm
      _ ≤ _ := by
        have h : (∫ x, ‖E x-g x‖ ∂μ) ≤ ∫ x, ‖X x-g x‖ ∂μ := hContr
        linarith
  have hI : ε*P/2 ≤ @approximationError Ω m₀ μ m X := by
    apply le_csInf
    · exact ⟨_, 0, stronglyMeasurable_zero, integrable_zero _ _ _, rfl⟩
    · rintro d ⟨g,hg,hig,rfl⟩
      linarith [hD g hg hig]
  change P ≤ _
  apply (le_div_iff₀ hε).2
  linarith

private theorem mass_cc (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    uniform (Icc (-q) q) = ENNReal.ofReal q := by
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Icc_subset_Icc (by linarith) h1), Real.volume_Icc]
  rw [show q - -q = 2*q by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc]
  have H : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have e : ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) := by norm_num
  rw [e,H,one_mul]

private theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have e : ENNReal.ofReal ((1:ℝ)- -1) = (2:ℝ≥0∞) := by norm_num
  rw [e]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem uniform_atomless : NullSingletonClass uniform := by
  constructor
  intro x
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  have he : (volume : Measure ℝ) ({x} ∩ Icc (-1) 1) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton x)
  simp [he]

private theorem measurable_stop (q : ℝ) {Y : ℝ → ℝ} (hY : Measurable Y) : Measurable (stopped q Y) := by
  exact measurable_const.piecewise (measurableSet_le measurable_id.abs measurable_const) hY

private theorem measurable_observation (q : ℝ) : Measurable (observation q) :=
  measurable_stop q measurable_id

private theorem condition_stopped (q : ℝ) (hq : 0 ≤ q) (Y : ℝ → ℝ) (hY : Measurable Y)
    (hi : Integrable Y uniform) (hCentral : (∫ x in Icc (-q) q, Y x ∂uniform) = 0) :
    uniform[Y | information q] =ᵐ[uniform] stopped q Y := by
  letI : IsProbabilityMeasure uniform := uniform_prob
  let S := Icc (-q) q
  have hSm : MeasurableSet S := measurableSet_Icc
  have hS (x : ℝ) : x ∈ S ↔ |x| ≤ q := abs_le.symm
  have hLe : information q ≤ (inferInstance : MeasurableSpace ℝ) := (measurable_observation q).comap_le
  have hForm : stopped q Y = Y - S.indicator Y := by
    funext x
    by_cases h : x ∈ S <;> simp [stopped, Set.indicator, h, ← hS]
  have hST : Integrable (stopped q Y) uniform := by
    rw [hForm]
    exact hi.sub (hi.indicator hSm)
  have fStop : stopped q Y = (fun z : ℝ ↦ if z = 0 then 0 else Y z) ∘ observation q := by
    funext x
    by_cases hx : |x| ≤ q
    · simp [observation, stopped, hx]
    · have hnx : x ≠ 0 := by rintro rfl; exact hx (by simpa using hq)
      simp [observation, stopped, hx, hnx]
  have hMeas : Measurable[information q] (stopped q Y) := by
    have hg : Measurable (fun z : ℝ ↦ if z = 0 then 0 else Y z) :=
      measurable_const.piecewise (measurableSet_singleton (0:ℝ)) hY
    rw [fStop]
    apply hg.comp
    exact measurable_iff_comap_le.mpr le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hLe hi (fun _ _ _ ↦ hST.integrableOn) ?_
    hMeas.stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  obtain ⟨B,hBm,rfl⟩ := hA
  rw [hForm]
  change (∫ x in observation q ⁻¹' B, Y x - S.indicator Y x ∂uniform) = _
  rw [integral_sub hi.integrableOn (hi.indicator hSm).integrableOn, setIntegral_indicator hSm]
  classical
  have hEq : (observation q ⁻¹' B) ∩ S = if 0 ∈ B then S else ∅ := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, observation, stopped, (hS x).mp hx]
    · simp [hx]
  rw [hEq]
  by_cases hb : 0 ∈ B <;> simp [hb, S, hCentral]

private theorem odd_integral (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (Y : ℝ → ℝ)
    (hOdd : ∀ t, Y (-t) = -Y t) : (∫ x in Icc (-q) q, Y x ∂uniform) = 0 := by
  rw [uniform, Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (by linarith) h1), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -q ≤ q)]
  have H := intervalIntegral.integral_comp_neg Y (a := -q) (b := q)
  simp only [neg_neg, hOdd, intervalIntegral.integral_neg] at H
  have he : (∫ (x : ℝ) in -q..q, Y x) = 0 := by linarith
  rw [he, smul_zero]

private theorem sign_meas : Measurable signPayoff := by
  apply measurable_const.piecewise measurableSet_Iio
  exact measurable_const.piecewise measurableSet_Ioi measurable_const

private theorem sign_odd (x : ℝ) : signPayoff (-x) = -signPayoff x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have H : 0 < -x := by linarith
    simp [signPayoff, h, H, not_lt.mpr H.le]
  · norm_num [signPayoff]
  · have H : -x < 0 := by linarith
    simp [signPayoff, h, H, not_lt.mpr h.le]

private theorem sign_norm (x : ℝ) : ‖signPayoff x‖ ≤ 1 := by
  unfold signPayoff
  split_ifs <;> norm_num

private theorem sign_norm_one (x : ℝ) (hx : x ≠ 0) : ‖signPayoff x‖ = 1 := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [signPayoff,h]
  · simp [signPayoff,h,not_lt.mpr h.le]

private theorem equal_prob {Y D : ℝ → ℝ} (h : Y =ᵐ[uniform] D) (G : ℝ → ℝ) (ε : ℝ) :
    uniform.real {x | ε < ‖Y x-G x‖} = uniform.real {x | ε < ‖D x-G x‖} := by
  simp only [measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [h] with x hx
  change (ε < ‖Y x - G x‖) = (ε < ‖D x - G x‖)
  rw [hx]

private theorem sign_prob (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (he : ε < 1) : uniform.real {x | ε < ‖stopped q signPayoff x - signPayoff x‖} = q := by
  letI : NullSingletonClass uniform := uniform_atomless
  have E : {x | ε < ‖stopped q signPayoff x - signPayoff x‖} =ᵐ[uniform] Icc (-q) q := by
    have H : ∀ᵐ x ∂uniform, x ≠ (0:ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_eq_eq_singleton] using (measure_singleton (μ := uniform) (0:ℝ))
    filter_upwards [H] with x hx
    apply propext
    change (ε < ‖stopped q signPayoff x - signPayoff x‖) ↔ (-q ≤ x ∧ x ≤ q)
    rw [← abs_le]
    by_cases hh : |x| ≤ q
    · simp only [stopped,hh,if_true,zero_sub,norm_neg,sign_norm_one x hx,he]
    · simp [stopped,hh,not_lt.mpr hε.le]
  simp only [measureReal_def]
  rw [measure_congr E, mass_cc q hq h1, ENNReal.toReal_ofReal hq]

private theorem id_prob (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    uniform.real {x | ε < ‖observation q x - x‖} = max (q-ε) 0 := by
  letI : IsProbabilityMeasure uniform := uniform_prob
  let r := min q ε
  have hr : 0 ≤ r := le_min hq hε.le
  have hrq : r ≤ q := min_le_left _ _
  have E : {x | ε < ‖observation q x - x‖} = Icc (-q) q \ Icc (-r) r := by
    ext x
    change (ε < ‖observation q x - x‖) ↔ ((-q ≤ x ∧ x ≤ q) ∧ ¬(-r ≤ x ∧ x ≤ r))
    rw [← abs_le, ← abs_le]
    by_cases hh : |x| ≤ q
    · simp [observation, stopped, hh, Real.norm_eq_abs, r, le_min_iff]
    · simp [observation, stopped, hh, not_lt.mpr hε.le]
  rw [E, measureReal_def, measure_sdiff (Icc_subset_Icc (by linarith) hrq)
    measurableSet_Icc.nullMeasurableSet (measure_ne_top _ _), mass_cc q hq h1,
    mass_cc r hr (hrq.trans h1), ← ENNReal.ofReal_sub _ hr, ENNReal.toReal_ofReal (sub_nonneg.mpr hrq)]
  dsimp [r]
  by_cases h : q ≤ ε <;> simp [min_def,h,max_def] <;> linarith

private theorem rate_model (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (uniform[signPayoff | information q]) =ᵐ[uniform] stopped q signPayoff ∧
    (uniform[(id : ℝ → ℝ) | information q]) =ᵐ[uniform] observation q ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      uniform.real {x | ε < ‖(uniform[signPayoff | information q]) x - signPayoff x‖} = q) ∧
    (∀ ε : ℝ, 0 < ε →
      uniform.real {x | ε < ‖(uniform[(id : ℝ → ℝ) | information q]) x - x‖} = max (q - ε) 0) := by
  letI : IsProbabilityMeasure uniform := uniform_prob
  have hSig : Integrable signPayoff uniform :=
    (integrable_const (1:ℝ)).mono' sign_meas.aestronglyMeasurable (Eventually.of_forall sign_norm)
  have hId : Integrable (id : ℝ → ℝ) uniform := by
    unfold uniform
    apply Integrable.smul_measure
    · exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    · norm_num
  have H := condition_stopped q hq signPayoff sign_meas hSig (odd_integral q hq h1 _ sign_odd)
  have J := condition_stopped q hq id measurable_id hId (odd_integral q hq h1 _ (fun _ ↦ rfl))
  refine ⟨H,J,?_,?_⟩
  · intro ε hε he
    exact (equal_prob H signPayoff ε).trans (sign_prob q hq h1 ε hε he)
  · intro ε hε
    exact (equal_prob J id ε).trans (id_prob q hq h1 ε hε)

private theorem all_information (q : ℕ → ℝ) (hMono : Antitone q) (h0 : ∀ n, 0 ≤ q n)
    (hlim : Tendsto q atTop (𝓝 0)) :
    Monotone (fun n ↦ information (q n)) ∧
      (⨆ n, information (q n)) = (inferInstance : MeasurableSpace ℝ) := by
  constructor
  · intro i j hij
    have H : observation (q i) = observation (q i) ∘ observation (q j) := by
      funext x
      by_cases h : |x| ≤ q j
      · simp [observation,stopped,h,h.trans (hMono hij),h0 i]
      · simp [observation,stopped,h]
    have hMeas : Measurable[information (q j)] (observation (q i)) := by
      rw [H]
      exact (measurable_observation _).comp (measurable_iff_comap_le.mpr le_rfl)
    exact hMeas.comap_le
  · let S := ⨆ n, information (q n)
    have hMeas (n : ℕ) : @Measurable ℝ ℝ S (borel ℝ) (observation (q n)) :=
      measurable_iff_comap_le.mpr (le_iSup (fun n ↦ information (q n)) n)
    have hPoint (x : ℝ) : Tendsto (fun n ↦ observation (q n) x) atTop (𝓝 x) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hlim
      intro n
      by_cases hx : |x| ≤ q n
      · simpa [observation,stopped,hx,Real.norm_eq_abs] using hx
      · simpa [observation,stopped,hx] using h0 n
    have hId : @Measurable ℝ ℝ S (borel ℝ) (id : ℝ → ℝ) :=
      @measurable_of_tendsto_metrizable ℝ ℝ S _ _ (borel ℝ) _ _ _ hMeas
        (tendsto_pi_nhds.mpr hPoint)
    apply le_antisymm
    · exact iSup_le (fun n ↦ (measurable_observation (q n)).comap_le)
    · have hB : Real.measurableSpace = borel ℝ := @BorelSpace.measurable_eq ℝ _ Real.measurableSpace _
      exact hB.trans_le (by simpa only [MeasurableSpace.comap_id] using hId.comap_le)

theorem OMA.solution : type_of% @OMA.S_mo_273844.main := by
  exact ⟨approximation_bound, uniform_prob, rate_model, all_information⟩
