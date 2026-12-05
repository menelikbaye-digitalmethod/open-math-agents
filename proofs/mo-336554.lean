import OMAStatements.S_mo_336554

namespace OMA.X_mo_336554

open OMA.S_mo_336554 Filter MeasureTheory Set
open scoped Topology

theorem li_derivative {x : ℝ} (hx : 1 < x) : HasDerivAt li (Real.log x)⁻¹ x := by
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Ioi 1) :=
    Real.differentiableOn_inv_log.continuousOn
  have hmeas : Measurable (fun t : ℝ => (Real.log t)⁻¹) := by fun_prop
  have hnear : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) x :=
    (hcont x hx).continuousAt (Ioi_mem_nhds hx)
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 x :=
    (hcont.mono (by
      intro t ht
      exact (lt_min (by norm_num) hx).trans_le ht.1)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hnear).const_add _

theorem li_continuous : ContinuousOn li (Ioi 1) := fun _ hx =>
  (li_derivative hx).continuousAt.continuousWithinAt

theorem li_increasing : StrictMonoOn li (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) li_continuous ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(li_derivative hx).deriv]
  exact inv_pos.mpr (Real.log_pos hx)

theorem g_derivative {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => t / Real.log t)
      ((1 - (Real.log x)⁻¹) * (Real.log x)⁻¹) x := by
  have hx0 : x ≠ 0 := by positivity
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  apply ((hasDerivAt_id' x).div (Real.hasDerivAt_log hx0) hlog).congr_deriv
  field_simp [hx0, hlog]

theorem g_tendsto : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop := by
  have hsmall : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpos : ∀ᶠ t : ℝ in atTop, Real.log t / t ∈ Ioi 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_pos (Real.log_pos ht) (by linarith)
  have h := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsmall hpos).inv_tendsto_nhdsGT_zero
  exact h.congr fun t => inv_div (Real.log t) t

theorem li_ratio : Tendsto (fun t : ℝ => li t / (t / Real.log t)) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun t => t / Real.log t
  have haux (c : ℝ) (hc : 1 < c) : ∀ᶠ t : ℝ in atTop, li t / g t < c := by
    let b := (c + 1) / 2
    have hb1 : 1 < b := by dsimp [b]; linarith
    have hbc : b < c := by dsimp [b]; linarith
    have hb0 : 0 < b := by linarith
    let a := Real.exp (b / (b - 1))
    have hA : 1 < a := Real.one_lt_exp_iff.mpr (div_pos hb0 (by linarith))
    have hmon : MonotoneOn (fun t => b * g t - li t) (Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
      · intro t ht
        have ht1 : 1 < t := hA.trans_le ht
        exact (((g_derivative ht1).const_mul b).sub (li_derivative ht1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht1 : 1 < t := hA.trans ht
        exact (((g_derivative ht1).const_mul b).sub (li_derivative ht1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht1 : 1 < t := hA.trans ht
        have hlog := Real.log_pos ht1
        have htlog : b / (b - 1) ≤ Real.log t := by
          rw [← Real.log_exp (b / (b - 1))]
          exact Real.log_le_log (by positivity) ht.le
        change 0 ≤ deriv ((fun y : ℝ => b * (y / Real.log y)) - li) t
        rw [(((g_derivative ht1).const_mul b).sub (li_derivative ht1)).deriv]
        have hmul := (div_le_iff₀ (sub_pos.mpr hb1)).mp htlog
        have hquot : b / Real.log t ≤ b - 1 := (div_le_iff₀ hlog).2 (by nlinarith)
        have hnonneg : 0 ≤ b * (1 - (Real.log t)⁻¹) - 1 := by
          rw [mul_sub, mul_one, ← div_eq_mul_inv]
          linarith
        nlinarith only [mul_nonneg hnonneg (inv_nonneg.mpr hlog.le)]
    let d := li a - b * g a
    have hdiv : Tendsto (fun t => d / g t) atTop (𝓝 0) := by
      have hg : Tendsto g atTop atTop := g_tendsto
      have hz : Tendsto (fun t => (g t)⁻¹) atTop (𝓝 0) := hg.inv_tendsto_atTop
      simpa only [div_eq_mul_inv, mul_zero] using hz.const_mul d
    filter_upwards [eventually_ge_atTop a, g_tendsto.eventually_gt_atTop 0,
      hdiv.eventually_lt_const (show 0 < c - b by linarith)] with t ht hg hd
    have hm := hmon (self_mem_Ici : a ∈ Ici a) (show t ∈ Ici a from ht) ht
    have hcompare : li t / g t ≤ b + d / g t := by
      rw [← mul_div_cancel_right₀ b hg.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right hg).2 (by dsimp [d]; linarith)
    linarith
  have hlower (c : ℝ) (hc : c < 1) : ∀ᶠ t : ℝ in atTop, c < li t / g t := by
    let b := (max c 0 + 1) / 2
    have hb1 : b < 1 := by dsimp [b]; linarith [max_lt hc zero_lt_one]
    have hbc : c < b := by dsimp [b]; linarith [le_max_left c (0 : ℝ)]
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hmon : MonotoneOn (fun t => li t - b * g t) (Ici (2 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
      · intro t ht
        have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
        exact ((li_derivative ht1).sub ((g_derivative ht1).const_mul b)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht1 : 1 < t := lt_trans (by norm_num) ht
        exact ((li_derivative ht1).sub ((g_derivative ht1).const_mul b)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht1 : 1 < t := lt_trans (by norm_num) ht
        have hlog := inv_nonneg.mpr (Real.log_pos ht1).le
        change 0 ≤ deriv (li - (fun y : ℝ => b * (y / Real.log y))) t
        rw [((li_derivative ht1).sub ((g_derivative ht1).const_mul b)).deriv]
        have hnonneg : 0 ≤ 1 - b * (1 - (Real.log t)⁻¹) := by
          nlinarith [mul_nonneg hb0 hlog]
        nlinarith only [mul_nonneg hnonneg hlog]
    let d := li 2 - b * g 2
    have hdiv : Tendsto (fun t => d / g t) atTop (𝓝 0) := by
      have hg : Tendsto g atTop atTop := g_tendsto
      have hz : Tendsto (fun t => (g t)⁻¹) atTop (𝓝 0) := hg.inv_tendsto_atTop
      simpa only [div_eq_mul_inv, mul_zero] using hz.const_mul d
    filter_upwards [eventually_ge_atTop (2 : ℝ), g_tendsto.eventually_gt_atTop 0,
      hdiv.eventually_const_lt (show c - b < 0 by linarith)] with t ht hg hd
    have hm := hmon (self_mem_Ici : (2 : ℝ) ∈ Ici 2) (show t ∈ Ici 2 from ht) ht
    have hcompare : b + d / g t ≤ li t / g t := by
      rw [← mul_div_cancel_right₀ b hg.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right hg).2 (by dsimp [d]; linarith)
    linarith
  exact tendsto_order.2 ⟨hlower, haux⟩

theorem li_tendsto : Tendsto li atTop atTop := by
  have hratio := li_ratio.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  apply tendsto_atTop.2
  intro b
  filter_upwards [hratio, g_tendsto.eventually_gt_atTop (max (2 * b) 0)] with t ht hg
  have hg0 : 0 < t / Real.log t := lt_of_le_of_lt (le_max_right _ _) hg
  have hg2 : 2 * b < t / Real.log t := lt_of_le_of_lt (le_max_left _ _) hg
  have h := (lt_div_iff₀ hg0).1 ht
  linarith

theorem li_small (b : ℝ) : ∃ a ∈ Ioi (1 : ℝ), li a < b := by
  let H : ℝ → ℝ := fun t => li t - Real.log (t - 1)
  have hd {t : ℝ} (ht : 1 < t) : HasDerivAt H ((Real.log t)⁻¹ - (t - 1)⁻¹) t := by
    have hlog : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (t - 1)⁻¹ t := by
      simpa only [one_div] using ((hasDerivAt_id' t).sub_const 1).log (sub_ne_zero.mpr ht.ne')
    exact (li_derivative ht).sub hlog
  have hmono : MonotoneOn H (Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
    · exact fun t ht => (hd ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hd ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hd ht).deriv, sub_nonneg]
      have ht1 : 1 < t := ht
      exact (inv_le_inv₀ (sub_pos.mpr ht1) (Real.log_pos ht1)).2
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht1))
  let u := min 0 (b - li 2 - 1)
  let a := 1 + Real.exp u
  have ha : 1 < a := by dsimp [a]; linarith [Real.exp_pos u]
  have ha2 : a ≤ 2 := by
    dsimp [a]
    have := Real.exp_le_exp.2 (min_le_left 0 (b - li 2 - 1))
    rw [Real.exp_zero] at this
    linarith
  refine ⟨a, ha, ?_⟩
  have hcompare := hmono (show a ∈ Ioi 1 from ha) (show (2 : ℝ) ∈ Ioi 1 by norm_num) ha2
  have hloga : Real.log (a - 1) = u := by
    rw [show a - 1 = Real.exp u by dsimp [a]; ring, Real.log_exp]
  dsimp [H] at hcompare
  rw [hloga, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, sub_zero] at hcompare
  linarith [min_le_right 0 (b - li 2 - 1)]

theorem li_exists (b : ℝ) : ∃ a ∈ Ioi (1 : ℝ), li a = b := by
  obtain ⟨a, ha, hlow⟩ := li_small b
  obtain ⟨hi, hhi⟩ := eventually_atTop.1 (li_tendsto.eventually_ge_atTop b)
  let c := max a hi
  have hac : a ≤ c := le_max_left _ _
  have hbc : b ≤ li c := hhi c (le_max_right _ _)
  have hc := intermediate_value_Icc hac (li_continuous.mono (fun t ht => ha.trans_le ht.1))
    (show b ∈ Icc (li a) (li c) from ⟨hlow.le, hbc⟩)
  obtain ⟨t, ht, he⟩ := hc
  exact ⟨t, ha.trans_le ht.1, he⟩

theorem ali_inverse (x : ℝ) : ali x ∈ Ioi (1 : ℝ) ∧ li (ali x) = x :=
  Function.invFunOn_pos (li_exists x)

noncomputable def li_orderIso : Ioi (1 : ℝ) ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t : Ioi (1 : ℝ) => li t)
    (fun t u htu => li_increasing t.2 u.2 htu)
    (fun x => ⟨⟨ali x, (ali_inverse x).1⟩, (ali_inverse x).2⟩)

theorem ali_continuous : Continuous ali := by
  have heq : ali = fun x => (li_orderIso.symm x : ℝ) := by
    funext x
    apply li_increasing.injOn (ali_inverse x).1 (li_orderIso.symm x).2
    rw [(ali_inverse x).2]
    exact (li_orderIso.apply_symm_apply x).symm
  rw [heq]
  exact continuous_subtype_val.comp li_orderIso.symm.continuous

theorem ali_tendsto : Tendsto ali atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c := max 2 b
  have hc : c ∈ Ioi (1 : ℝ) := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (li c)] with x hx
  have hca : c ≤ ali x := by
    apply (li_increasing.le_iff_le hc (ali_inverse x).1).1
    rwa [(ali_inverse x).2]
  exact (le_max_right _ _).trans hca

theorem log_li_ratio :
    Tendsto (fun t => Real.log (li t) / Real.log t) atTop (𝓝 1) := by
  have hlogpart : Tendsto (fun t : ℝ => Real.log (li t / (t / Real.log t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp li_ratio
  have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h1 : Tendsto (fun t => Real.log (li t / (t / Real.log t)) / Real.log t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hlogpart.mul hinv
  have h2 : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hl := (h1.sub h2).const_add (1 : ℝ)
  rw [sub_zero, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), li_tendsto.eventually_gt_atTop 0] with t ht hli
  have ht0 : 0 < t := by linarith
  have hg := Real.log_pos ht
  rw [Real.log_div hli.ne' (div_pos ht0 hg).ne', Real.log_div ht0.ne' hg.ne']
  field_simp <;> ring

theorem ali_ratio : Tendsto (fun t => ali t / (t * Real.log t)) atTop (𝓝 1) := by
  have h := ((li_ratio.mul log_li_ratio).inv₀ (show (1 : ℝ) * 1 ≠ 0 by norm_num)).comp ali_tendsto
  rw [mul_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hx : 1 < ali t := (ali_inverse t).1
  have hli := (ali_inverse t).2
  change (li (ali t) / (ali t / Real.log (ali t)) *
      (Real.log (li (ali t)) / Real.log (ali t)))⁻¹ = _
  rw [hli]
  field_simp [(Real.log_pos hx).ne', (Real.log_pos ht).ne',
    show ali t ≠ 0 by linarith, show t ≠ 0 by linarith]

noncomputable def comparison (t : ℝ) : ℝ := Real.log t / t ^ 2

theorem comparison_antiderivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -((Real.log x + 1) / x)) (comparison t) t := by
  apply (((Real.hasDerivAt_log ht.ne').add_const 1).div (hasDerivAt_id' t) ht.ne').neg.congr_deriv
  unfold comparison
  field_simp [ht.ne'] <;> ring

theorem comparison_primitive_tendsto :
    Tendsto (fun t : ℝ => -((Real.log t + 1) / t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  simpa only [add_div, one_div, add_zero, neg_zero] using
    (h.add (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))).neg

theorem comparison_pos {t : ℝ} (ht : 1 < t) : 0 < comparison t :=
  div_pos (Real.log_pos ht) (sq_pos_of_pos (by linarith))

theorem comparison_integral {X : ℝ} (hX : 1 ≤ X) :
    (∫ t in Ioi X, comparison t) = (Real.log X + 1) / X := by
  have hd (t : ℝ) (ht : t ∈ Ici X) := comparison_antiderivative (show 0 < t by linarith [ht.out])
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun t ht => (comparison_pos (lt_of_le_of_lt hX ht)).le) comparison_primitive_tendsto

theorem comparison_integrable :
    IntegrableOn comparison (Ioi 1) := by
  have hd (t : ℝ) (ht : t ∈ Ici 1) := comparison_antiderivative (show 0 < t by linarith [ht.out])
  exact integrableOn_Ioi_deriv_of_nonneg' hd
    (fun t ht => (comparison_pos ht).le) comparison_primitive_tendsto

theorem integrand_ratio : Tendsto (fun t => integrand t / comparison t) atTop (𝓝 1) := by
  refine ali_ratio.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  unfold integrand comparison
  field_simp [(Real.log_pos ht).ne', show t ≠ 0 by linarith]

theorem integrand_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ integrand t := by
  unfold integrand
  have h : 1 < ali t := (ali_inverse t).1
  positivity

theorem integrand_continuousOn : ContinuousOn integrand (Ioi (0 : ℝ)) := by
  apply ali_continuous.continuousOn.div ((continuous_id.pow 3).continuousOn)
  intro t ht
  exact pow_ne_zero 3 (ne_of_gt ht)

theorem integrand_integrable : IntegrableOn integrand (Ioi 1) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (integrand_ratio.eventually_lt_const (show (1 : ℝ) < 2 by norm_num))
  let b := max a 1
  have hb : 1 ≤ b := le_max_right _ _
  have hB (t : ℝ) (ht : t ∈ Ioi b) : integrand t ≤ 2 * comparison t := by
    have ht1 := lt_of_le_of_lt hb ht
    exact ((div_lt_iff₀ (comparison_pos ht1)).1 (ha t
      ((le_max_left a 1).trans ht.out.le))).le
  have hmeas : Measurable integrand := by
    unfold integrand
    exact ali_continuous.measurable.div ((continuous_id.pow 3).measurable)
  have htail : IntegrableOn integrand (Ioi b) := by
    have hg := (comparison_integrable.mono_set (Ioi_subset_Ioi hb)).const_mul (2 : ℝ)
    exact hg.mono_nonneg hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => integrand_nonneg (hb.trans_lt ht)))
      (ae_restrict_of_forall_mem measurableSet_Ioi hB)
  have hcompact : IntegrableOn integrand (Icc 1 b) :=
    (integrand_continuousOn.mono (fun t ht => zero_lt_one.trans_le ht.1)).integrableOn_Icc
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  exact (hcompact.mono_set Ioc_subset_Icc_self).union htail

theorem integral_tail_ratio :
    Tendsto (fun X => (∫ x in Ioi X, integrand x) / ((Real.log X + 1) / X)) atTop (𝓝 1) := by
  have hcompare {b X : ℝ} (hX : 1 < X) :
      (∀ t ∈ Ioi X, integrand t ≤ b * comparison t) →
      (∫ t in Ioi X, integrand t) / ((Real.log X + 1) / X) ≤ b := by
    intro h
    have hint := setIntegral_mono_on
      (integrand_integrable.mono_set (Ioi_subset_Ioi hX.le))
      ((comparison_integrable.mono_set (Ioi_subset_Ioi hX.le)).const_mul b)
      measurableSet_Ioi h
    rw [integral_const_mul, comparison_integral hX.le] at hint
    have hd : 0 < (Real.log X + 1) / X := div_pos (by linarith [Real.log_pos hX]) (by linarith)
    exact (div_le_iff₀ hd).2 hint
  have hcompare' {b X : ℝ} (hX : 1 < X) :
      (∀ t ∈ Ioi X, b * comparison t ≤ integrand t) →
      b ≤ (∫ t in Ioi X, integrand t) / ((Real.log X + 1) / X) := by
    intro h
    have hint := setIntegral_mono_on
      ((comparison_integrable.mono_set (Ioi_subset_Ioi hX.le)).const_mul b)
      (integrand_integrable.mono_set (Ioi_subset_Ioi hX.le)) measurableSet_Ioi h
    rw [integral_const_mul, comparison_integral hX.le] at hint
    have hd : 0 < (Real.log X + 1) / X := div_pos (by linarith [Real.log_pos hX]) (by linarith)
    exact (le_div_iff₀ hd).2 hint
  apply tendsto_order.2
  constructor
  · intro c hc
    let b := (c + 1) / 2
    have hbc : c < b := by dsimp [b]; linarith
    have hb1 : b < 1 := by dsimp [b]; linarith
    obtain ⟨a, ha⟩ := eventually_atTop.1 (integrand_ratio.eventually_const_lt hb1)
    filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (1 : ℝ)] with X hXa hX
    refine hbc.trans_le (hcompare' hX fun t ht => ?_)
    exact ((lt_div_iff₀ (comparison_pos (hX.trans ht))).1 (ha t (hXa.trans ht.out.le))).le
  · intro c hc
    let b := (c + 1) / 2
    have hbc : b < c := by dsimp [b]; linarith
    have hb1 : 1 < b := by dsimp [b]; linarith
    obtain ⟨a, ha⟩ := eventually_atTop.1 (integrand_ratio.eventually_lt_const hb1)
    filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (1 : ℝ)] with X hXa hX
    refine (hcompare hX fun t ht => ?_).trans_lt hbc
    exact ((div_lt_iff₀ (comparison_pos (hX.trans ht))).1 (ha t (hXa.trans ht.out.le))).le

end OMA.X_mo_336554

open OMA.S_mo_336554 OMA.X_mo_336554 Filter MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_336554.main := by
  refine ⟨integrand_integrable, ?_⟩
  have h : Tendsto (fun X : ℝ => 1 + (Real.log X)⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa only [add_zero] using hinv.const_add (1 : ℝ)
  have hprod := integral_tail_ratio.mul h
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  rw [← intervalIntegral.integral_Ioi_sub_Ioi integrand_integrable hX.le, sub_sub_cancel]
  have hlog := Real.log_pos hX
  have hX0 : X ≠ 0 := by linarith
  have hp : Real.log X + 1 ≠ 0 := by linarith
  field_simp [hlog.ne', hX0, hp]
