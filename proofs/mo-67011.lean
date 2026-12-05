import OMAStatements.S_mo_67011

-- Credit: @i-kacba
-- The expansion is DLMF 6.6.2. The constant is obtained from the derivative of Γ at one.

namespace OMA.Mo67011

open OMA.S_mo_67011 MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

private def termDeriv (n : ℕ) (w : ℂ) : ℂ := - ((-w) ^ n / ((n + 1).factorial : ℂ))

private theorem hasDerivAt_term (n : ℕ) (w : ℂ) :
    HasDerivAt (seriesTerm n) (termDeriv n w) w := by
  unfold seriesTerm termDeriv
  refine (((hasDerivAt_id w).neg.pow (n + 1)).div_const
    (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))).congr_deriv ?_
  have h₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h₂ : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  simp only [Nat.add_sub_cancel, Pi.neg_apply, id_eq]
  field_simp <;> ring

private theorem hasDerivAt_series (w : ℂ) :
    HasDerivAt series (∑' n, termDeriv n w) w := by
  let R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hw : w ∈ Metric.ball (0 : ℂ) R := by
    simpa [R, Metric.mem_ball, dist_zero_right] using lt_add_one ‖w‖
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hmajor (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) R) :
      ‖termDeriv n y‖ ≤ R ^ n / (n.factorial : ℝ) := by
    have hy' : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    simp only [termDeriv, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact Nat.le_succ n
  exact hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun n y _ => hasDerivAt_term n y)
    hmajor h0 (by simp [seriesTerm]) hw

private theorem derivative_at_nonzero (w : ℂ) (hw : w ≠ 0) :
    HasDerivAt series ((Complex.exp (-w) - 1) / w) w := by
  have hsum : HasSum (fun n : ℕ => (-w) ^ n / (n.factorial : ℂ)) (Complex.exp (-w)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have htail : (∑' n : ℕ, (-w) ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      Complex.exp (-w) - 1 := by
    have h := hsum.summable.tsum_eq_zero_add
    rw [hsum.tsum_eq] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [h]
    ring
  refine (hasDerivAt_series w).congr_deriv ?_
  rw [← htail, ← tsum_div_const]
  apply tsum_congr
  intro n
  simp only [termDeriv, pow_succ]
  have hn : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  field_simp <;> ring

private theorem series_zero : series 0 = 0 := by simp [series, seriesTerm]

private theorem segment_mem (z : ℂ) (hz : z ∈ Complex.slitPlane) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : segmentPoint z s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  by_cases h0 : s = 0
  · subst s
    simp [segmentPoint]
  have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
  rcases hz with hz | hz
  · left
    simp only [segmentPoint, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_pos hpos hz, hs.2]
  · right
    simpa [segmentPoint] using mul_ne_zero h0 hz

private theorem segment_integral (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    (∫ s in (0 : ℝ)..1, (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) =
      Complex.log z + series z - series 1 := by
  have hmem (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) := segment_mem z hz (by simpa using hs)
  have hder (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => Complex.log (segmentPoint z t) + series (segmentPoint z t))
        ((Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) s := by
    let w := segmentPoint z s
    have hw := Complex.slitPlane_ne_zero (hmem s hs)
    have hprim : HasDerivAt (fun u : ℂ => Complex.log u + series u) (Complex.exp (-w) / w) w := by
      refine ((Complex.hasDerivAt_log (hmem s hs)).add (derivative_at_nonzero w hw)).congr_deriv ?_
      change w⁻¹ + (Complex.exp (-w) - 1) / w = Complex.exp (-w) / w
      rw [← one_div, ← add_div]
      congr 1
      ring
    have ha : HasDerivAt (fun u : ℂ => 1 + u * (z - 1)) (z - 1) (s : ℂ) := by
      simpa using (hasDerivAt_mul_const (z - 1) (x := (s : ℂ))).const_add (1 : ℂ)
    exact (hprim.comp (s : ℂ) ha).comp_ofReal
  have hc : Continuous (segmentPoint z) := by unfold segmentPoint; fun_prop
  have hI : IntervalIntegrable (fun s : ℝ =>
      (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) volume 0 1 :=
    (((Complex.continuous_exp.comp hc.neg).continuousOn.div hc.continuousOn
      (fun s hs => Complex.slitPlane_ne_zero (hmem s hs))).mul continuousOn_const).intervalIntegrable
  simpa [segmentPoint] using intervalIntegral.integral_eq_sub_of_hasDerivAt hder hI

private def integrand (t : ℝ) : ℝ := Real.log t * Real.exp (-t)

private def tailIntegrand (t : ℝ) : ℝ := Real.exp (-t) / t

private theorem integrable_near : IntervalIntegrable integrand volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).norm).mono' ?_ ?_
  · exact (by unfold integrand; fun_prop : Measurable integrand).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [integrand, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))

private theorem integrable_far : IntegrableOn integrand (Ioi 1) := by
  have hmajor : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) (by norm_num)
  refine (hmajor.mono_set (Ioi_subset_Ioi (by norm_num))).mono' ?_ ?_
  · exact (by unfold integrand; fun_prop : Measurable integrand).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    simp only [integrand, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht.le),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos ht0])
      (Real.exp_nonneg _)

private theorem integrable_tail : IntegrableOn tailIntegrand (Ioi 1) := by
  refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
  · exact (by unfold tailIntegrand; fun_prop : Measurable tailIntegrand).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [tailIntegrand, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht0)]
    exact div_le_self (Real.exp_nonneg _) ht.le

private theorem integral_near_eq : ((∫ t in (0 : ℝ)..1, integrand t : ℝ) : ℂ) = series 1 := by
  let g : ℝ → ℂ := fun t => (((1 - Real.exp (-t)) * Real.log t : ℝ) : ℂ) + series (t : ℂ)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g (integrand t : ℂ) t := by
    have hexp : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_sub (1 : ℝ)
    refine ((hexp.mul (Real.hasDerivAt_log ht.ne')).ofReal_comp.add
      ((derivative_at_nonzero (t : ℂ) (by exact_mod_cast ht.ne')).comp_ofReal)).congr_deriv ?_
    simp only [integrand, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_neg]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp <;> ring
  have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
    have hprod : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hlog.norm)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have ht0 : 0 < t := ht
      have hp : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ht0.le))
      have hle : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have hs : Tendsto (fun t : ℝ => series (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Differentiable ℂ series := fun w => (hasDerivAt_series w).differentiableAt
      have hl : ContinuousAt (fun t : ℝ => series (t : ℂ)) (0 : ℝ) :=
        (hc.continuous.comp Complex.continuous_ofReal).continuousAt
      have hl' := hl.continuousWithinAt (s := Ioi (0 : ℝ))
      simpa [ContinuousWithinAt, series_zero] using hl'
    simpa [g, Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hprod).add hs
  have hg1 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (series 1)) := by
    have ht := (hg 1 zero_lt_one).continuousAt.continuousWithinAt (s := Iio 1)
    simpa [ContinuousWithinAt, g] using ht
  have hi : IntervalIntegrable (fun t => (integrand t : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp integrable_near.1,
      Complex.ofRealCLM.integrable_comp integrable_near.2⟩
  simpa only [intervalIntegral.integral_ofReal, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun t ht => hg t ht.1) hi hg0 hg1

private theorem integral_far_eq : (∫ t in Ioi (1 : ℝ), integrand t) =
    ∫ t in Ioi (1 : ℝ), tailIntegrand t := by
  let g : ℝ → ℝ := fun t => -Real.exp (-t) * Real.log t
  have hg (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : HasDerivAt g (integrand t - tailIntegrand t) t := by
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    refine (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg.mul
      (Real.hasDerivAt_log ht0)).congr_deriv ?_
    change -(Real.exp (-t) * -1) * Real.log t + (-Real.exp (-t)) * t⁻¹ =
      Real.log t * Real.exp (-t) - Real.exp (-t) / t
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    refine squeeze_zero_norm' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    simp only [g, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.log_nonneg ht)]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos ht0])
      (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hg (integrable_far.sub integrable_tail) hlim
  rw [integral_sub integrable_far integrable_tail] at hFTC
  apply sub_eq_zero.mp
  simpa [g] using hFTC

private theorem gamma_constant :
    ((∫ t in Ioi (1 : ℝ), tailIntegrand t : ℝ) : ℂ) + series 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  have hΓ := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hsame : Complex.GammaIntegral =ᶠ[𝓝 (1 : ℂ)] Complex.Gamma := by
    have hpos : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hpos] with s hs using (Complex.Gamma_eq_integral hs).symm
  have hfull : (∫ t in Ioi (0 : ℝ), (integrand t : ℂ)) = -(Real.eulerMascheroniConstant : ℂ) := by
    simpa [integrand] using (hΓ.congr_of_eventuallyEq hsame.symm).unique Complex.hasDerivAt_Gamma_one
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext t; constructor <;> simp <;> grind
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  rw [integral_complex_ofReal, ← hsplit, setIntegral_union hd measurableSet_Ioi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp integrable_near) integrable_far,
    ← intervalIntegral.integral_of_le zero_le_one, integral_far_eq, Complex.ofReal_add,
    integral_near_eq] at hfull
  simpa [add_comm] using hfull

end

end OMA.Mo67011

open OMA.S_mo_67011 OMA.Mo67011 in
theorem OMA.solution : type_of% @OMA.S_mo_67011.main := by
  intro z hz
  unfold exponentialIntegral
  rw [segment_integral z hz]
  have hc := gamma_constant
  change _ + series 1 = _ at hc
  unfold tailIntegrand at hc
  linear_combination hc
