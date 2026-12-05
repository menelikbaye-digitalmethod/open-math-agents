import OMAStatements.S_mo_307957

open MeasureTheory Set Filter Matrix Complex
open scoped MatrixGroups ModularForm Topology

open OMA.S_mo_307957 UpperHalfPlane

private theorem sl_eval (m : ℤ) (f : ℍ → ℂ) (g : G) (z : ℍ) :
    (f ∣[m] embedGL g) z = f (embedGL g • z) * denom (embedGL g) z ^ (-m) := by
  rw [ModularForm.slash_apply]
  simp [σ]

private theorem rot_denom (u : ℂ) (hu : ‖u‖ = 1) :
    denom (embedGL (rot u hu)) UpperHalfPlane.I = u := by
  change (u.im : ℂ) * Complex.I + (u.re : ℂ) = u
  rw [add_comm, Complex.re_add_im]

private theorem rot_fixes (u : ℂ) (hu : ‖u‖ = 1) :
    embedGL (rot u hu) • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), rot_denom]
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  rw [div_eq_iff hn]
  have he : num (embedGL (rot u hu)) UpperHalfPlane.I = u * Complex.I := by
    change (u.re : ℂ) * Complex.I + ((-u.im : ℝ) : ℂ) = u * Complex.I
    rw [Complex.ofReal_neg]
    calc
      _ = ((u.re : ℂ) + (u.im : ℂ) * Complex.I) * Complex.I := by
        linear_combination -(u.im : ℂ) * Complex.I_sq
      _ = _ := by rw [Complex.re_add_im]
  simpa [mul_comm] using he

private theorem rotation_char (m : ℤ) (hm : m ≠ 0) :
    ∃ (u : ℂ) (_hu : ‖u‖ = 1), u ^ (-m) = -1 := by
  let θ : ℝ := -(Real.pi / (m : ℝ))
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  refine ⟨u, Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [show u = Complex.exp ((θ : ℂ) * Complex.I) by rfl, ← Complex.exp_int_mul]
  convert Complex.exp_pi_mul_I using 2
  simp only [θ, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_intCast, Int.cast_neg]
  field_simp

private theorem lift_right_neg (m : ℤ) (f : ModularForm 𝒮ℒ m) (hm : m ≠ 0) :
    ∃ r : G, ∀ q : Space, lift m f (right r q) = - lift m f q := by
  obtain ⟨u, hu, hpow⟩ := rotation_char m hm
  refine ⟨rot u hu, ?_⟩
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  change liftOnGroup m f (g * rot u hu) = - liftOnGroup m f g
  unfold liftOnGroup
  rw [map_mul, SlashAction.slash_mul, sl_eval, rot_fixes, rot_denom, hpow, mul_neg_one]

private theorem value_zero (f : ModularForm 𝒮ℒ 0) :
    lift 0 f = Function.const _ (f UpperHalfPlane.I) := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
  funext q
  refine Quotient.inductionOn q ?_
  intro g
  change liftOnGroup 0 f g = f UpperHalfPlane.I
  unfold liftOnGroup
  rw [sl_eval, neg_zero, zpow_zero, mul_one, hc]
  rfl

private theorem integral_vanish {m : ℤ} (hm : m ≠ 0) (f : ModularForm 𝒮ℒ m)
    [MeasurableSpace Space] (μ : Measure Space) (hμ : ∀ r : G, MeasurePreserving (right r) μ μ)
    (hf : Integrable (lift m f) μ) : ∫ q, lift m f q ∂μ = 0 := by
  obtain ⟨r, hr⟩ := lift_right_neg m f hm
  have ha : AEStronglyMeasurable (lift m f) (μ.map (right r)) := by
    rw [(hμ r).map_eq]
    exact hf.aestronglyMeasurable
  have hi := integral_map (hμ r).measurable.aemeasurable ha
  rw [(hμ r).map_eq] at hi
  simp only [hr, integral_neg] at hi
  linear_combination (1/2 : ℂ) * hi

private theorem tau_im {p : ℝ × ℝ} (hp : 0 < p.2) : (tau p).im = p.2 := by
  have him : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa [add_im, mul_im] using hp
  rw [tau, ofComplex_apply_of_im_pos him]
  simp [add_im, mul_im]

private theorem tau_continuous : ContinuousOn tau {p : ℝ × ℝ | 0 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have he (p : {p : ℝ × ℝ // 0 < p.2}) : (tau p : ℂ) = (p.val.1 : ℂ) + (p.val.2 : ℂ) * Complex.I := by
    have him : 0 < ((p.val.1 : ℂ) + (p.val.2 : ℂ) * Complex.I).im := by
      simpa [add_im, mul_im] using p.2
    rw [tau, ofComplex_apply_of_im_pos him]
  exact (show Continuous (fun p : {p : ℝ × ℝ // 0 < p.2} =>
    (p.val.1 : ℂ) + (p.val.2 : ℂ) * Complex.I) by fun_prop).congr (fun p => (he p).symm)

private theorem density_continuous (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))) :
    ContinuousOn (density k f) {p : ℝ × ℝ | 0 < p.2} := by
  unfold density
  apply ((ModularFormClass.holo f).continuous.continuousOn.comp tau_continuous (mapsTo_univ _ _)).norm.mul
  exact continuous_snd.continuousOn.rpow_const (by intro p hp; exact Or.inl (ne_of_gt hp))

private theorem width_bounds {p : ℝ × ℝ} (hp : p ∈ domain) : (1/2 : ℝ) ≤ p.2 := by
  obtain ⟨hx, hy, hxy⟩ := hp
  have hh : (-1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ) := hx
  have ha : |p.1| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith [hh.1], hh.2⟩
  have hx2 := pow_le_pow_left₀ (abs_nonneg p.1) ha 2
  rw [sq_abs] at hx2
  by_contra! h
  have hy2 := pow_le_pow_left₀ hy.le h.le 2
  nlinarith

private theorem strip_subset_domain {T : ℝ} (hT : 1 ≤ T) : width ×ˢ Ioi T ⊆ domain := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨hx, by linarith [show T < y from hy], ?_⟩
  change 1 ≤ x ^ 2 + y ^ 2
  nlinarith [show T < y from hy, sq_nonneg x]

private theorem exp_envelope {k : ℕ} {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun y : ℝ => y ^ ((k : ℝ) - 2) * Real.exp (-c * y)) (Ioi T) := by
  have h : IntegrableOn (fun y : ℝ => y ^ (k : ℝ) * Real.exp (-c * y)) (Ioi (0 : ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hc)
  have h' := h.mono_set (show Ioi T ⊆ Ioi (0 : ℝ) from Ioi_subset_Ioi (by linarith))
  apply Integrable.mono' h'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ((continuous_id.continuousOn.rpow_const (s := Ioi T) ?_).mul (by fun_prop))
    intro y hy
    have hy0 : 0 < y := by linarith [show T < y from hy]
    exact Or.inl hy0.ne'
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun y hy => by
      have hy1 : 1 ≤ y := hT.trans (le_of_lt hy)
      have hy0 : 0 < y := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
        (Real.exp_nonneg _)

private theorem cusp_integrable (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ)))
    (hzero : IsZeroAtImInfty f) : IntegrableOn (density k f) domain := by
  obtain ⟨c, hc, E⟩ := ModularFormClass.exp_decay_atImInfty' f hzero
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp E
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hM
  let T := max A 1
  have hT : 1 ≤ T := le_max_right _ _
  let compact : Set (ℝ × ℝ) := width ×ˢ Icc (1/2) T
  let tail : Set (ℝ × ℝ) := width ×ˢ Ioi T
  have hcpt : IsCompact compact := isCompact_Icc.prod isCompact_Icc
  have hcptpos : compact ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => by
    change 0 < p.2
    linarith [show (1/2 : ℝ) ≤ p.2 from hp.2.1]
  have hci : IntegrableOn (density k f) compact := ((density_continuous k f).mono hcptpos).integrableOn_compact hcpt
  have hti : IntegrableOn (density k f) tail := by
    have htm : MeasurableSet tail := measurableSet_Icc.prod measurableSet_Ioi
    let : IsFiniteMeasure (volume.restrict width) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact isCompact_Icc.measure_lt_top⟩
    have hi := (exp_envelope (k := k) hc hT).const_mul M
    have hi' : IntegrableOn (fun p : ℝ × ℝ => M * (p.2 ^ ((k : ℝ) - 2) * Real.exp (-c * p.2))) tail := by
      unfold IntegrableOn tail
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hi.comp_snd (volume.restrict width)
    apply Integrable.mono' hi'
    · apply ContinuousOn.aestronglyMeasurable _ htm
      refine (density_continuous k f).mono fun p (hp : p ∈ tail) => ?_
      change 0 < p.2
      linarith [show T < p.2 from hp.2]
    · rw [ae_restrict_iff' htm]
      filter_upwards with p hp
      have hy : 0 < p.2 := by linarith [show T < p.2 from hp.2]
      have hA' : A ≤ (tau p).im := by rw [tau_im hy]; exact (le_max_left _ _).trans hp.2.le
      have hb := hA (tau p) hA'
      change ‖f (tau p)‖ ≤ M * ‖Real.exp (-c * (tau p).im)‖ at hb
      simp only [Real.norm_of_nonneg (Real.exp_nonneg _), tau_im hy] at hb
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold density; positivity)]
      unfold density
      calc
        _ ≤ (M * Real.exp (-c * p.2)) * p.2 ^ ((k : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hy.le _)
        _ = _ := by ring
  refine (hci.union hti).mono_set ?_
  intro p hp
  rcases le_or_gt p.2 T with h | h
  · exact Or.inl ⟨hp.1, width_bounds hp, h⟩
  · exact Or.inr ⟨hp.1, h⟩

private theorem noncusp_diverges (k : ℕ) (hk : 0 < k) (f : ModularForm 𝒮ℒ (2 * (k : ℤ)))
    (hzero : ¬ IsZeroAtImInfty f) : ¬ IntegrableOn (density k f) domain := by
  let a := valueAtInfty f
  have ha' : Tendsto f atImInfty (𝓝 a) := by
    obtain ⟨c, hc, h⟩ := ModularFormClass.exp_decay_sub_atImInfty' f
    have he : Tendsto (fun z : ℍ => Real.exp (-c * z.im)) atImInfty (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc) (Filter.tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)
    have ht := h.trans_tendsto he
    simpa [a] using ht.add_const a
  have ha : a ≠ 0 := by
    intro h
    apply hzero
    simpa [IsZeroAtImInfty, ZeroAtFilter, h] using ha'
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnear : ∀ᶠ z : ℍ in atImInfty, ‖f z - a‖ < ‖a‖ / 2 := by
    have H := ha'.eventually_mem (Metric.ball_mem_nhds a (half_pos ha0))
    simpa only [Metric.mem_ball, dist_eq_norm] using H
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hnear
  let T := max A 1
  have hT : 1 ≤ T := le_max_right _ _
  let tail := width ×ˢ Ioi T
  have hTailMeas : MeasurableSet tail := measurableSet_Icc.prod measurableSet_Ioi
  have hlower (p : ℝ × ℝ) (hp : p ∈ tail) :
      (‖a‖ / 2) * p.2 ^ ((k : ℝ) - 2) ≤ density k f p := by
    have hy : 0 < p.2 := by linarith [show T < p.2 from hp.2]
    have hb := hA (tau p) (by rw [tau_im hy]; exact (le_max_left _ _).trans hp.2.le)
    change ‖f (tau p) - a‖ < ‖a‖ / 2 at hb
    have ht : ‖a‖ ≤ ‖f (tau p)‖ + ‖f (tau p) - a‖ := by
      simpa [norm_sub_rev] using (norm_le_insert' a (f (tau p)))
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hy.le _)
  intro hi
  have hi' := hi.mono_set (strip_subset_domain hT)
  have hlo : IntegrableOn (fun p : ℝ × ℝ => (‖a‖ / 2) * p.2 ^ ((k : ℝ) - 2)) tail := by
    apply Integrable.mono' hi'
    · apply ContinuousOn.aestronglyMeasurable _ hTailMeas
      apply continuousOn_const.mul
      apply continuous_snd.continuousOn.rpow_const
      intro p hp
      exact Or.inl (by linarith [show T < p.2 from hp.2])
    · rw [ae_restrict_iff' hTailMeas]
      exact Eventually.of_forall fun p hp => by
        have hy : 0 < p.2 := by linarith [show T < p.2 from hp.2]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy.le _))]
        exact hlower p hp
  have hpow : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ ((k : ℝ) - 2)) tail := by
    have H := hlo.const_mul (‖a‖ / 2)⁻¹
    change Integrable (fun p : ℝ × ℝ => p.2 ^ ((k : ℝ) - 2))
      ((volume : Measure (ℝ × ℝ)).restrict tail)
    simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (half_pos ha0)), one_mul] using H
  unfold IntegrableOn tail at hpow
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hpow
  have H := ((integrable_prod_iff hpow.aestronglyMeasurable).mp hpow).1
  have hw : (volume.restrict width : Measure ℝ) ≠ 0 := by
    intro hz
    have he := congrArg (fun μ : Measure ℝ => μ Set.univ) hz
    norm_num [Measure.restrict_apply_univ, width, Real.volume_Icc] at he
  let : NeBot (ae (volume.restrict width : Measure ℝ)) := ae_neBot.2 hw
  obtain ⟨x, hx⟩ := H.exists
  have hs := (integrableOn_Ioi_rpow_iff (s := (k : ℝ) - 2) (by linarith : 0 < T)).mp hx
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private theorem domain_measurable : MeasurableSet domain := by
  have hw : MeasurableSet width := measurableSet_Icc
  change MeasurableSet ((Prod.fst ⁻¹' width) ∩
    ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}))
  exact (hw.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_const (by fun_prop)))

private theorem density_measurable (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))) :
    AEStronglyMeasurable (density k f) ((volume : Measure (ℝ × ℝ)).restrict domain) :=
  ((density_continuous k f).mono fun _ hp => hp.2.1).aestronglyMeasurable domain_measurable

private theorem source_integrability [MeasurableSpace Space] (μ : Measure Space)
    (hcoord : HaarNormCoordinates μ) (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ)))
    (hm : AEStronglyMeasurable (lift (2 * (k : ℤ)) f) μ) :
    Integrable (lift (2 * (k : ℤ)) f) μ ↔ IntegrableOn (density k f) domain := by
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict domain] density k f := by
    refine ae_restrict_of_forall_mem domain_measurable (fun p hp => ?_)
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.2.1.le _)
  simp only [IntegrableOn, Integrable, hm, density_measurable k f, true_and,
    hasFiniteIntegral_iff_norm (lift (2 * (k : ℤ)) f), hasFiniteIntegral_iff_ofReal hnonneg]
  rw [hcoord k f, ENNReal.mul_lt_top_iff]
  have hC : ENNReal.ofReal (3 / Real.pi) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (div_pos (by norm_num) Real.pi_pos)).ne'
  simp only [ENNReal.ofReal_lt_top, true_and, hC, false_or]
  exact ⟨fun h => h.elim id (by simp +contextual), Or.inl⟩

private theorem iwasawa_norm (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))) (z : ℍ)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ‖liftOnGroup (2 * (k : ℤ)) f (z.toSL2R * rot u hu)‖ = ‖f z‖ * z.im ^ k := by
  have harg : embedGL z.toSL2R • UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  have hden : denom (embedGL z.toSL2R) UpperHalfPlane.I = ((1 / Real.sqrt z.im : ℝ) : ℂ) := by
    change (↑(0 : ℝ) : ℂ) * Complex.I + _ = _
    simp
  unfold liftOnGroup
  rw [map_mul, SlashAction.slash_mul, sl_eval, rot_fixes, rot_denom, sl_eval, harg, hden]
  simp only [norm_mul, norm_zpow, hu, _root_.one_zpow, mul_one, norm_real]
  apply congrArg (‖f z‖ * ·)
  rw [Real.norm_of_nonneg (by positivity), _root_.zpow_neg, ← _root_.inv_zpow, one_div, inv_inv,
    show 2 * (k : ℤ) = ((2*k : ℕ) : ℤ) by norm_cast, zpow_natCast, pow_mul, Real.sq_sqrt z.im_pos.le]

theorem OMA.solution : type_of% @OMA.S_mo_307957.main := by
  intro _ μ _ hμ hmeas hcoord
  refine ⟨?_, ?_, ?_, iwasawa_norm⟩
  · intro f
    rw [value_zero]
    change (∫ _ : Space, (f : ℍ → ℂ) UpperHalfPlane.I ∂μ) = (f : ℍ → ℂ) UpperHalfPlane.I
    rw [integral_const, probReal_univ, one_smul]
  · intro m hm f hf
    exact integral_vanish hm f μ hμ hf
  · intro k hk f
    rw [source_integrability μ hcoord k f (hmeas _ f)]
    exact ⟨fun h => by by_contra hn; exact noncusp_diverges k hk f hn h, cusp_integrable k f⟩
