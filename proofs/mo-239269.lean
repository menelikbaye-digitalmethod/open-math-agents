import OMAStatements.S_mo_239269

/- Crux. Put a(n) = 4^(n+2), K(z) = z log z and
   S_a(z) = K(z+a+1) - K(z+a) - K(z-a) + K(z-a-1) + π i.
   Put H(z) = z + (log 2 / π) ∑' n, S_{a(n)}(z).
   For every n : ℕ and every s : ℝ with |s| = 1, the total variation
   on [0, 1] of x ↦ exp(i H(s (a(n)+x))) is at most
   20 (n+1) (1/2)^n. These are all the pieces of the boundary trace
   away from the circles of radii (1/2)^n and their limit 0.
   The construction is an explicit analogue of the staircase on
   pp. 592–593 of Gnuschke-Hauschild, doi:10.1007/BF01160898. -/

open Set Filter OMA.S_mo_239269
open scoped Topology

noncomputable section

namespace MO239269

private def threshold (n : ℕ) : ℝ := 4 ^ (n + 2)

private def logPrimitive (z : ℂ) : ℂ := z * Complex.log z

private def step (a : ℝ) (z : ℂ) : ℂ :=
  logPrimitive (z + (a : ℂ) + 1) - logPrimitive (z + (a : ℂ)) -
    logPrimitive (z - (a : ℂ)) + logPrimitive (z - (a : ℂ) - 1) +
    (Real.pi : ℂ) * Complex.I

private def phase (z : ℂ) : ℂ :=
  z + ((Real.log 2 / Real.pi : ℝ) : ℂ) * ∑' n, step (threshold n) z

private def upperMap (z : ℂ) : ℂ := Complex.exp (Complex.I * phase z)

private def anglePoint (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private def cayley (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)

private def counterexample (z : ℂ) : ℂ := if z = 1 then 0 else upperMap (cayley z)

private def upper : Set ℂ := {z | 0 < z.im}

private def closedUpper : Set ℂ := {z | 0 ≤ z.im}

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

private theorem threshold_succ (n : ℕ) : threshold (n + 1) = 4 * threshold n := by
  unfold threshold
  rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ, mul_comm]

private theorem threshold_strictMono : StrictMono threshold := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [threshold_succ]
  linarith [threshold_pos n]

private theorem logPrimitive_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt logPrimitive (Complex.log z + 1) z := by
  change HasDerivAt (id * Complex.log) _ _
  simpa only [id_eq, one_mul, mul_inv_cancel₀ (Complex.slitPlane_ne_zero hz)] using
    (hasDerivAt_id z).mul (Complex.hasDerivAt_log hz)

private theorem logPrimitive_continuous : ContinuousOn logPrimitive closedUpper := by
  intro z hz
  by_cases hzero : z = 0
  · subst z
    apply ContinuousAt.continuousWithinAt
    have hn : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : ℂ)
    have hlog : Tendsto (fun w : ℂ ↦ ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.continuous_mul_log.tendsto 0).comp hn
    have hbound := hlog.abs.add (hn.mul_const Real.pi)
    rw [ContinuousAt, show logPrimitive 0 = 0 by simp [logPrimitive]]
    refine squeeze_zero_norm (fun w ↦ ?_) (by simpa using hbound)
    rw [logPrimitive, norm_mul]
    calc
      ‖w‖ * ‖Complex.log w‖ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (Complex.norm_le_abs_re_add_abs_im (Complex.log w)).trans ?_
        rw [Complex.log_re, Complex.log_im]
        exact add_le_add_right (Complex.abs_arg_le_pi w) _
      _ = _ := mul_add _ _ _
  · by_cases hslit : z ∈ Complex.slitPlane
    · exact (continuousAt_id.mul (continuousAt_clog hslit)).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hslit
      have hneg : z.re < 0 := lt_of_le_of_ne hslit.1 (fun h ↦ hzero (Complex.ext h hslit.2))
      exact continuousWithinAt_id.mul
        (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hneg hslit.2)

private theorem step_continuous (a : ℝ) : ContinuousOn (step a) closedUpper := by
  unfold step
  refine (((logPrimitive_continuous.comp (by fun_prop) ?_).sub
    (logPrimitive_continuous.comp (by fun_prop) ?_)).sub
    (logPrimitive_continuous.comp (by fun_prop) ?_)).add
    (logPrimitive_continuous.comp (by fun_prop) ?_) |>.add continuousOn_const
  all_goals intro z hz; simpa [closedUpper] using hz

private theorem step_diff (a : ℝ) : DifferentiableOn ℂ (step a) upper := by
  intro z hz
  have hslit (w : ℂ) (hw : w.im = z.im) : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (.inr (hw ▸ (show 0 < z.im from hz).ne'))
  apply DifferentiableAt.differentiableWithinAt
  unfold step
  refine DifferentiableAt.add ?_ (differentiableAt_const _)
  exact (((logPrimitive_deriv (hslit _ (by simp))).differentiableAt.comp z (by fun_prop)).sub
    ((logPrimitive_deriv (hslit _ (by simp))).differentiableAt.comp z (by fun_prop))).sub
    ((logPrimitive_deriv (hslit _ (by simp))).differentiableAt.comp z (by fun_prop)) |>.add
    ((logPrimitive_deriv (hslit _ (by simp))).differentiableAt.comp z (by fun_prop))

private def stepKernel (z : ℂ) (t : ℝ) : ℂ :=
  Complex.log (z + (t : ℂ)) - Complex.log (z - (t : ℂ)) +
    (Real.pi : ℂ) * Complex.I

private theorem stepKernel_continuous {z : ℂ} (hz : z ∈ upper) :
    Continuous (stepKernel z) := by
  have hslit (w : ℂ) (hw : w.im = z.im) : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (.inr (hw ▸ (show 0 < z.im from hz).ne'))
  exact (((by fun_prop : Continuous (fun t : ℝ ↦ z + (t : ℂ))).clog
      (fun _ ↦ hslit _ (by simp))).sub
    ((by fun_prop : Continuous (fun t : ℝ ↦ z - (t : ℂ))).clog
      (fun _ ↦ hslit _ (by simp)))).add continuous_const

open MeasureTheory intervalIntegral in
private theorem step_integral (a : ℝ) {z : ℂ} (hz : z ∈ upper) :
    step a z = ∫ t in a..a+1, stepKernel z t := by
  have hp (t : ℝ) : z + (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (.inr (by simpa using (show 0 < z.im from hz).ne'))
  have hm (t : ℝ) : z - (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (.inr (by simpa using (show 0 < z.im from hz).ne'))
  have hder (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ logPrimitive (z + (t : ℂ)) + logPrimitive (z - (t : ℂ)) +
        (t : ℂ) * ((Real.pi : ℂ) * Complex.I)) (stepKernel z t) t := by
    have hplus := ((logPrimitive_deriv (hp t)).comp_const_add z (t : ℂ)).comp_ofReal
    have hminus := ((logPrimitive_deriv (hm t)).comp_const_sub z (t : ℂ)).comp_ofReal
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((Real.pi : ℂ) * Complex.I))
        ((Real.pi : ℂ) * Complex.I) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const ((Real.pi : ℂ) * Complex.I)).comp_ofReal
    have hvalue : stepKernel z t =
        Complex.log (z + (t : ℂ)) + 1 + (-(Complex.log (z - (t : ℂ)) + 1)) +
          (Real.pi : ℂ) * Complex.I := by
      unfold stepKernel
      ring
    rw [hvalue]
    exact (hplus.add hminus).add hlin
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
    ((stepKernel_continuous hz).intervalIntegrable _ _)]
  simp only [Complex.ofReal_add, Complex.ofReal_one]
  unfold step
  rw [show z + ((a : ℂ) + 1) = z + (a : ℂ) + 1 by ring,
    show z - ((a : ℂ) + 1) = z - (a : ℂ) - 1 by ring]
  ring

private theorem log_upper_neg {w : ℂ} (hw : 0 < w.im) :
    Complex.log w = Complex.log (-w) + (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re, Complex.mul_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw, Complex.mul_im]

private theorem stepKernel_small {z : ℂ} (hz : z ∈ upper) {t : ℝ} (ht : 0 < t)
    (hzt : 2 * ‖z‖ ≤ t) :
    ‖stepKernel z t‖ ≤ 3 * ‖z‖ / t := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hnorm : ‖z / (t : ℂ)‖ = ‖z‖ / t := by
    simp [abs_of_pos ht]
  have hhalf : ‖z / (t : ℂ)‖ ≤ 1 / 2 := by
    rw [hnorm, div_le_iff₀ ht]
    linarith
  have hh : ‖-(z / (t : ℂ))‖ ≤ 1 / 2 := by simpa using hhalf
  have h1 := Complex.mem_slitPlane_of_norm_lt_one (hhalf.trans_lt (by norm_num))
  have h2 := Complex.mem_slitPlane_of_norm_lt_one (hh.trans_lt (by norm_num))
  have he : stepKernel z t =
      Complex.log (1 + z / (t : ℂ)) - Complex.log (1 + -(z / (t : ℂ))) := by
    unfold stepKernel
    rw [log_upper_neg (w := z - (t : ℂ)) (by simpa using (show 0 < z.im from hz))]
    rw [show z + (t : ℂ) = (t : ℂ) * (1 + z / (t : ℂ)) by field_simp; ring,
      show -(z - (t : ℂ)) = (t : ℂ) * (1 + -(z / (t : ℂ))) by field_simp; ring,
      Complex.log_ofReal_mul ht (Complex.slitPlane_ne_zero h1),
      Complex.log_ofReal_mul ht (Complex.slitPlane_ne_zero h2)]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  have hplus := Complex.norm_log_one_add_half_le_self hhalf
  have hminus := Complex.norm_log_one_add_half_le_self hh
  rw [hnorm] at hplus
  rw [norm_neg, hnorm] at hminus
  rw [mul_div_assoc]
  linarith

open intervalIntegral in
private theorem step_small_upper {z : ℂ} (hz : z ∈ upper) {a : ℝ}
    (ha : 0 < a) (hza : 2 * ‖z‖ ≤ a) : ‖step a z‖ ≤ 3 * ‖z‖ / a := by
  rw [step_integral a hz]
  have hle : a ≤ a + 1 := by linarith
  simpa only [add_sub_cancel_left, abs_one, mul_one] using
    (norm_integral_le_of_norm_le_const (a := a) (b := a+1) (C := 3 * ‖z‖ / a)
      (f := stepKernel z) (by
        rw [uIoc_of_le hle]
        intro t ht
        exact (stepKernel_small hz (ha.trans ht.1) (hza.trans ht.1.le)).trans
          (div_le_div_of_nonneg_left (by positivity) ha ht.1.le)))

private theorem closure_upper : closure upper = closedUpper := by
  exact Complex.closure_setOfPred_lt_im 0

private theorem stepKernel_im (z : ℂ) (t : ℝ) :
    (stepKernel z t).im = (z + (t : ℂ)).arg - (z - (t : ℂ)).arg + Real.pi := by
  simp [stepKernel, Complex.log_im, Complex.mul_im]

private theorem stepKernel_nonneg {z : ℂ} (hz : z ∈ upper) (t : ℝ) :
    0 ≤ (stepKernel z t).im := by
  rw [stepKernel_im]
  have hp : 0 ≤ (z + (t : ℂ)).arg :=
    Complex.arg_nonneg_iff.mpr (by simpa using (show 0 < z.im from hz).le)
  linarith [Complex.arg_le_pi (z - (t : ℂ))]

private theorem stepKernel_large {z : ℂ} (hz : z ∈ upper) {t : ℝ}
    (ht : 0 ≤ t) (htz : t ≤ ‖z‖) : Real.pi / 2 ≤ (stepKernel z t).im := by
  let p := z + (t : ℂ)
  let q := z - (t : ℂ)
  have hp : 0 < p.im := by simpa [p] using (show 0 < z.im from hz)
  have hq : 0 < q.im := by simpa [q] using (show 0 < z.im from hz)
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have harg := congrArg Real.Angle.toReal (Complex.arg_div_coe_angle hp0 hq0)
  rw [← Real.Angle.coe_sub,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc (p / q)),
    Real.Angle.toReal_coe_eq_self_iff.mpr] at harg
  swap
  · exact ⟨by linarith [Complex.arg_nonneg_iff.mpr hp.le,
        Complex.arg_lt_pi_iff.mpr (Or.inr hq.ne')],
      by linarith [Complex.arg_nonneg_iff.mpr hq.le, Complex.arg_le_pi p]⟩
  have hre : 0 ≤ (p / q).re := by
    rw [Complex.div_re, ← add_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    have he : p.re * q.re + p.im * q.im = ‖z‖ ^ 2 - t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [p, q]
      ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr htz) (add_nonneg (norm_nonneg z) ht)]
  have habs := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).1
  rw [stepKernel_im]
  change Real.pi / 2 ≤ p.arg - q.arg + Real.pi
  linarith

open MeasureTheory intervalIntegral in
private theorem step_im_ge_of_kernel (a : ℝ) {z : ℂ} (hz : z ∈ upper) {c : ℝ}
    (hc : ∀ t ∈ Icc a (a + 1), c ≤ (stepKernel z t).im) : c ≤ (step a z).im := by
  have hcont := stepKernel_continuous hz
  have hi : IntervalIntegrable (stepKernel z) volume a (a+1) := hcont.intervalIntegrable _ _
  rw [step_integral a hz]
  change c ≤ Complex.imCLM (∫ t in a..a+1, stepKernel z t)
  rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
  have h := integral_mono_on (μ := volume) (by linarith : a ≤ a+1) (intervalIntegrable_const (c := c))
    ((Complex.continuous_im.comp hcont).intervalIntegrable a (a+1)) hc
  simpa [intervalIntegral.integral_const] using h

private theorem step_nonneg {z : ℂ} (hz : z ∈ closedUpper) (a : ℝ) :
    0 ≤ (step a z).im := by
  apply le_on_closure (s := upper) (f := fun _ : ℂ ↦ 0) (g := fun w ↦ (step a w).im)
    (fun _ hw ↦ step_im_ge_of_kernel a hw fun t _ ↦ stepKernel_nonneg hw t)
    continuousOn_const
  · rw [closure_upper]
    exact Complex.continuous_im.comp_continuousOn (step_continuous a)
  · rwa [closure_upper]

private theorem step_large {z : ℂ} (hz : z ∈ closedUpper) {a : ℝ}
    (ha : 0 ≤ a) (hza : a+1 < ‖z‖) : Real.pi / 2 ≤ (step a z).im := by
  have hcont : ContinuousOn
      (fun w : ℂ ↦ min (‖w‖ - (a+1)) (Real.pi / 2 - (step a w).im)) (closure upper) := by
    rw [closure_upper]
    exact (continuous_norm.continuousOn.sub continuousOn_const).inf
      (continuousOn_const.sub (Complex.continuous_im.comp_continuousOn (step_continuous a)))
  have h := le_on_closure (s := upper)
      (f := fun w : ℂ ↦ min (‖w‖ - (a+1)) (Real.pi / 2 - (step a w).im))
      (g := fun _ ↦ 0)
      (fun w hw ↦ by
        by_cases hw' : a+1 ≤ ‖w‖
        · exact (min_le_right _ _).trans (sub_nonpos.mpr
            (step_im_ge_of_kernel a hw fun _ ht ↦ stepKernel_large hw (ha.trans ht.1)
              (ht.2.trans hw')))
        · exact (min_le_left _ _).trans (by linarith))
      hcont continuousOn_const (closure_upper.symm ▸ hz)
  rcases min_le_iff.mp h with h | h <;> linarith

private theorem step_small {z : ℂ} (hz : z ∈ closedUpper) {a : ℝ}
    (ha : 0 < a) (hza : 2 * ‖z‖ < a) : ‖step a z‖ ≤ 3 * ‖z‖ / a := by
  have hcont : ContinuousOn
      (fun w : ℂ ↦ min (a / 2 - ‖w‖) (‖step a w‖ - 3 * ‖w‖ / a)) (closure upper) := by
    rw [closure_upper]
    have := step_continuous a
    fun_prop
  have h := le_on_closure (s := upper) (f := fun w : ℂ ↦
      min (a / 2 - ‖w‖) (‖step a w‖ - 3 * ‖w‖ / a)) (g := fun _ ↦ 0)
      (fun w hw ↦ by
        by_cases hw' : 2 * ‖w‖ ≤ a
        · exact (min_le_right _ _).trans (sub_nonpos.mpr (step_small_upper hw ha hw'))
        · exact (min_le_left _ _).trans (by linarith))
      hcont continuousOn_const (closure_upper.symm ▸ hz)
  rcases min_le_iff.mp h with h | h
  · linarith
  · linarith

private theorem threshold_tendsto : Tendsto threshold atTop atTop := by
  unfold threshold
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
    (tendsto_add_atTop_nat 2)

private theorem summable_step_bound (R : ℝ) :
    Summable (fun n ↦ 3 * R / threshold n) := by
  have h : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.mul_left (3 * R / 16)).congr fun n ↦ ?_
  simp only [threshold, pow_add, div_pow, one_pow]
  norm_num <;> ring

private theorem eventually_step_bound (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedUpper, ‖z‖ ≤ R →
      ‖step (threshold n) z‖ ≤ 3 * R / threshold n := by
  filter_upwards [threshold_tendsto.eventually (eventually_gt_atTop (2 * R))] with n hn z hz hzR
  exact (step_small hz (threshold_pos n) (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) (threshold_pos n).le)

private theorem summable_steps {z : ℂ} (hz : z ∈ closedUpper) :
    Summable (fun n ↦ step (threshold n) z) :=
  (summable_step_bound ‖z‖).of_norm_bounded_eventually
    (by simpa only [Nat.cofinite_eq_atTop] using
      (eventually_step_bound ‖z‖).mono fun _ hn ↦ hn z hz le_rfl)

private theorem phase_im {z : ℂ} (hz : z ∈ closedUpper) :
    (phase z).im = z.im + (Real.log 2 / Real.pi) * ∑' n, (step (threshold n) z).im := by
  simp only [phase, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_tsum (summable_steps hz)]

private theorem upperMap_norm (z : ℂ) : ‖upperMap z‖ = Real.exp (-(phase z).im) := by
  simp [upperMap, Complex.norm_exp, Complex.mul_re]

private theorem upperMap_small {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closedUpper, R < ‖z‖ → ‖upperMap z‖ < ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log ε / (Real.log 2 / 2))
  have hN' : -Real.log ε < (N : ℝ) * (Real.log 2 / 2) :=
    (div_lt_iff₀ (by positivity)).mp hN
  refine ⟨threshold N + 1, by linarith [threshold_pos N], fun z hz hR ↦ ?_⟩
  have hs : Summable (fun n ↦ (step (threshold n) z).im) :=
    Complex.imCLM.summable (summable_steps hz)
  have hlower : (N : ℝ) * (Real.pi / 2) ≤ ∑' n, (step (threshold n) z).im := by
    calc
      _ = ∑ _n ∈ Finset.range N, Real.pi / 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, (step (threshold n) z).im := by
        refine Finset.sum_le_sum fun n hn ↦ step_large hz (threshold_pos n).le ?_
        exact (add_le_add_left (threshold_strictMono.monotone (Finset.mem_range.mp hn).le) _).trans_lt hR
      _ ≤ _ := hs.sum_le_tsum _ fun n _ ↦ step_nonneg hz (threshold n)
  have hphase : (N : ℝ) * (Real.log 2 / 2) ≤ (phase z).im := by
    rw [phase_im hz]
    have hmul := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ Real.log 2 / Real.pi)
    have he : Real.log 2 / Real.pi * ((N : ℝ) * (Real.pi / 2)) =
        (N : ℝ) * (Real.log 2 / 2) := by
      field_simp [Real.pi_ne_zero]
    rw [he] at hmul
    linarith [(show 0 ≤ z.im from hz)]
  rw [upperMap_norm, ← Real.exp_log hε, Real.exp_lt_exp]
  linarith

private theorem stepSum_continuous :
    ContinuousOn (fun z ↦ ∑' n, step (threshold n) z) closedUpper := by
  intro z hz
  let R := ‖z‖ + 1
  have hlocal : Metric.ball 0 R ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa [R] using lt_add_one ‖z‖)
  rw [← continuousWithinAt_inter hlocal]
  refine (tendstoUniformlyOn_tsum_of_cofinite_eventually (summable_step_bound R) ?_).continuousOn
    (Frequently.of_forall fun s ↦ continuousOn_finsetSum _ fun n _ ↦
      (step_continuous (threshold n)).mono inter_subset_left) z
    ⟨hz, mem_of_mem_nhds hlocal⟩
  simpa only [Nat.cofinite_eq_atTop] using
    (eventually_step_bound R).mono fun _ hn w hw ↦
      hn w hw.1 (mem_ball_zero_iff.mp hw.2).le

private theorem upperMap_continuous : ContinuousOn upperMap closedUpper := by
  unfold upperMap phase
  have := stepSum_continuous
  fun_prop

private theorem stepSum_diff : DifferentiableOn ℂ (fun z ↦ ∑' n, step (threshold n) z) upper := by
  have hopen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  let R := ‖z‖ + 1
  let U := upper ∩ Metric.ball (0 : ℂ) R
  have hU : IsOpen U := hopen.inter Metric.isOpen_ball
  have hzU : z ∈ U := ⟨hz, by simpa [R] using lt_add_one ‖z‖⟩
  have hbound : ∀ᶠ n in cofinite, ∀ w ∈ U, ‖step (threshold n) w‖ ≤ 3 * R / threshold n := by
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_step_bound R).mono fun _ hn w hw ↦
      hn w (show 0 ≤ w.im from (show 0 < w.im from hw.1).le) (mem_ball_zero_iff.mp hw.2).le
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' n, step (threshold n) w) U :=
    (tendstoUniformlyOn_tsum_of_cofinite_eventually (summable_step_bound R) hbound)
      |>.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦
          (step_diff (threshold n)).mono inter_subset_left) hU
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

private theorem upperMap_diff : DifferentiableOn ℂ upperMap upper := by
  unfold upperMap phase
  have := stepSum_diff
  fun_prop

private theorem logPrimitive_real_re (x : ℝ) :
    (logPrimitive (x : ℂ)).re = x * Real.log x := by
  simp [logPrimitive, Complex.mul_re, Complex.log_ofReal_re]

private theorem step_real_re (a x : ℝ) :
    (step a (x : ℂ)).re = (x+a+1) * Real.log (x+a+1) - (x+a) * Real.log (x+a) -
      (x-a) * Real.log (x-a) + (x-a-1) * Real.log (x-a-1) := by
  simp only [step, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, logPrimitive_real_re]

open MeasureTheory intervalIntegral in
private theorem step_real_re_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hgap : x < a ∨ a+1 < x) :
    (step a (x : ℂ)).re = ∫ t in a..a+1, (Real.log (x+t) - Real.log (x-t)) := by
  have hne (t : ℝ) (ht : t ∈ Icc a (a+1)) : x-t ≠ 0 := by
    rcases hgap with h | h
    · exact (sub_neg.mpr (h.trans_le ht.1)).ne
    · exact (sub_pos.mpr (ht.2.trans_lt h)).ne'
  have hp (t : ℝ) (ht : t ∈ Icc a (a+1)) : x+t ≠ 0 :=
    (add_pos_of_pos_of_nonneg hx (ha.trans ht.1)).ne'
  have hder (t : ℝ) (ht : t ∈ Icc a (a+1)) :
      HasDerivAt (fun t : ℝ ↦ (x+t) * Real.log (x+t) + (x-t) * Real.log (x-t))
        (Real.log (x+t) - Real.log (x-t)) t := by
    have h₁ := (Real.hasDerivAt_mul_log (hp t ht)).comp_const_add x t
    have h₂ := (Real.hasDerivAt_mul_log (hne t ht)).comp_const_sub x t
    have he : Real.log (x+t) - Real.log (x-t) =
        (Real.log (x+t) + 1) + -(Real.log (x-t) + 1) := by ring
    rw [he]
    exact h₁.add h₂
  have hab : a ≤ a+1 := by linarith
  have hc : ContinuousOn (fun t ↦ Real.log (x+t) - Real.log (x-t)) (Icc a (a+1)) :=
    (((by fun_prop : Continuous (fun t : ℝ ↦ x+t)).continuousOn.log hp).sub
      ((by fun_prop : Continuous (fun t : ℝ ↦ x-t)).continuousOn.log hne))
  rw [integral_eq_sub_of_hasDerivAt (fun t ht ↦ hder t (by rwa [uIcc_of_le hab] at ht))
    (hc.intervalIntegrable_of_Icc (μ := volume) hab), step_real_re]
  rw [show x-(a+1) = x-a-1 by ring]
  ring

open MeasureTheory intervalIntegral in
private theorem kernel_real_intervalIntegrable {a w : ℝ} (ha : 0 ≤ a)
    (hw : 0 < w) (hwa : w < a ∨ a+1 < w) :
    IntervalIntegrable (fun t ↦ Real.log (w+t) - Real.log (w-t)) volume a (a+1) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  refine (((by fun_prop : Continuous (fun t : ℝ ↦ w+t)).continuousOn.log ?_).sub
    ((by fun_prop : Continuous (fun t : ℝ ↦ w-t)).continuousOn.log ?_))
  · exact fun t ht ↦ (add_pos_of_pos_of_nonneg hw (ha.trans ht.1)).ne'
  · intro t ht
    rcases hwa with hlt | hgt
    · exact (sub_neg.mpr (hlt.trans_le ht.1)).ne
    · exact (sub_pos.mpr (ht.2.trans_lt hgt)).ne'

open MeasureTheory intervalIntegral in
private theorem kernel_real_integral_cmp {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hy : 0 < y) (hxa : x < a ∨ a+1 < x) (hya : y < a ∨ a+1 < y)
    (h : ∀ t ∈ Icc a (a+1), Real.log (x+t) - Real.log (x-t) ≤
      Real.log (y+t) - Real.log (y-t)) :
    (step a (x : ℂ)).re ≤ (step a (y : ℂ)).re := by
  have hab : a ≤ a+1 := by linarith
  rw [step_real_re_integral ha hx hxa, step_real_re_integral ha hy hya]
  exact integral_mono_on hab (kernel_real_intervalIntegrable ha hx hxa)
    (kernel_real_intervalIntegrable ha hy hya) h

open MeasureTheory intervalIntegral in
private theorem step_real_re_past {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hax : a+1 ≤ 3*x/5) : 0 ≤ (step a (x : ℂ)).re ∧ (step a (x : ℂ)).re ≤ 3 := by
  have hgap : a+1 < x := by linarith
  have hab : a ≤ a+1 := by linarith
  rw [step_real_re_integral ha hx (Or.inr hgap)]
  constructor
  · apply integral_nonneg hab
    intro t ht
    exact sub_nonneg.mpr (Real.log_le_log (by linarith [ht.2]) (by linarith [ha.trans ht.1]))
  · have h := integral_mono_on (μ := volume) hab
      (kernel_real_intervalIntegrable ha hx (Or.inr hgap)) (intervalIntegrable_const (c := (3 : ℝ)))
      (fun t ht ↦ by
        have hp : 0 < x+t := by linarith [ha.trans ht.1]
        have hm : 0 < x-t := by linarith [ht.2]
        rw [← Real.log_div hp.ne' hm.ne']
        have hb : (x+t)/(x-t) ≤ 4 := (div_le_iff₀ hm).2 (by linarith [ht.2])
        linarith [Real.log_le_sub_one_of_pos (div_pos hp hm)])
    simpa [intervalIntegral.integral_const] using h

private theorem step_real_re_future {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hxy : x ≤ y) (hya : y < a) : (step a (x : ℂ)).re ≤ (step a (y : ℂ)).re := by
  refine kernel_real_integral_cmp ha hx (hx.trans_le hxy) (Or.inl (hxy.trans_lt hya))
    (Or.inl hya) ?_
  intro t ht
  rw [← Real.log_neg_eq_log (x-t), ← Real.log_neg_eq_log (y-t), neg_sub, neg_sub]
  refine sub_le_sub (Real.log_le_log (by linarith [ha.trans ht.1]) (by linarith))
    (Real.log_le_log (by linarith [ht.1]) (by linarith))

private theorem step_real_re_past_antitone {a x y : ℝ} (ha : 0 ≤ a) (hx : a+1 < x)
    (hxy : x ≤ y) : (step a (y : ℂ)).re ≤ (step a (x : ℂ)).re := by
  have hx0 : 0 < x := by linarith
  refine kernel_real_integral_cmp ha (hx0.trans_le hxy) hx0 (Or.inr (hx.trans_le hxy))
    (Or.inr hx) ?_
  intro t ht
  have ht0 := ha.trans ht.1
  have hxm : 0 < x-t := sub_pos.mpr (ht.2.trans_lt hx)
  have hym : 0 < y-t := hxm.trans_le (sub_le_sub_right hxy t)
  have hxp := add_pos_of_pos_of_nonneg hx0 ht0
  have hyp := add_pos_of_pos_of_nonneg (hx0.trans_le hxy) ht0
  rw [← Real.log_div hyp.ne' hym.ne', ← Real.log_div hxp.ne' hxm.ne']
  apply Real.log_le_log (div_pos hyp hym)
  apply (div_le_div_iff₀ hym hxm).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) ht0]

private theorem closedUpper_real (x : ℝ) : (x : ℂ) ∈ closedUpper := by
  change 0 ≤ (x : ℂ).im
  simp

private theorem threshold_min (n : ℕ) : 16 ≤ threshold n := by
  have h := threshold_strictMono.monotone (Nat.zero_le n)
  norm_num [threshold] at h ⊢
  exact h

private theorem threshold_growth (n : ℕ) : 16 * ((n : ℝ)+1) ≤ threshold n := by
  induction n with
  | zero => norm_num [threshold]
  | succ n ih =>
    rw [threshold_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem phase_re_real (x : ℝ) :
    (phase (x : ℂ)).re = x + (Real.log 2 / Real.pi) * ∑' n, (step (threshold n) (x : ℂ)).re := by
  simp only [phase, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_tsum (summable_steps (closedUpper_real x))]

private theorem phase_long_increment (n : ℕ) :
    threshold n / 2 ≤ (phase ((3 * threshold n : ℝ) : ℂ)).re -
      (phase ((2 * threshold n : ℝ) : ℂ)).re := by
  let a := threshold n
  let x := 2*a
  let y := 3*a
  let B := fun m : ℕ ↦ if m < n+1 then (3 : ℝ) else 0
  have hB0 (m : ℕ) (hm : m ∉ Finset.range (n+1)) : B m = 0 := by
    simpa only [B, if_neg (show ¬ m < n+1 by simpa using hm)]
  have hB : Summable B := summable_of_ne_finset_zero hB0
  have hBsum : (∑' m, B m) = 3 * ((n : ℝ)+1) := by
    rw [tsum_eq_sum hB0]
    calc
      _ = ∑ _m ∈ Finset.range (n+1), (3 : ℝ) := by
        exact Finset.sum_congr rfl (fun m hm ↦ if_pos (Finset.mem_range.mp hm))
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hsx : Summable (fun m ↦ (step (threshold m) (x : ℂ)).re) :=
    Complex.reCLM.summable (summable_steps (closedUpper_real x))
  have hsy : Summable (fun m ↦ (step (threshold m) (y : ℂ)).re) :=
    Complex.reCLM.summable (summable_steps (closedUpper_real y))
  have ha : 16 ≤ a := threshold_min n
  have hcompare (m : ℕ) : (step (threshold m) (x : ℂ)).re ≤
      (step (threshold m) (y : ℂ)).re + B m := by
    by_cases hm : m < n+1
    · have ht : threshold m ≤ a := threshold_strictMono.monotone (show m ≤ n by omega)
      rw [show B m = 3 from if_pos hm]
      have h₁ := step_real_re_past (x := x) (threshold_pos m).le
        (by dsimp [x]; linarith) (by dsimp [x]; linarith)
      have h₂ := step_real_re_past (x := y) (threshold_pos m).le
        (by dsimp [y]; linarith) (by dsimp [y]; linarith)
      linarith [h₁.2, h₂.1]
    · have ha' : 4*a ≤ threshold m := by
        rw [← threshold_succ]
        exact threshold_strictMono.monotone (by omega)
      rw [show B m = 0 from if_neg hm, add_zero]
      exact step_real_re_future (threshold_pos m).le (by dsimp [x]; linarith)
        (by dsimp [x, y]; linarith) (by dsimp [y]; linarith)
  have hsum := hsx.tsum_le_tsum hcompare (hsy.add hB)
  rw [hsy.tsum_add hB, hBsum] at hsum
  have hc : 0 ≤ Real.log 2 / Real.pi := by positivity
  have hc' : Real.log 2 / Real.pi ≤ 1 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.pi_gt_three]
  have hmag := mul_le_mul_of_nonneg_left hsum hc
  rw [mul_add] at hmag
  have hind := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 3 * ((n : ℝ)+1))
  change a/2 ≤ (phase (y : ℂ)).re - (phase (x : ℂ)).re
  rw [phase_re_real y, phase_re_real x]
  dsimp [x, y] at *
  have hg : 16 * ((n : ℝ)+1) ≤ a := threshold_growth n
  linarith

private theorem logPrimitive_real_im (x : ℝ) :
    (logPrimitive (x : ℂ)).im = Real.pi * min x 0 := by
  change ((x : ℂ) * Complex.log (x : ℂ)).im = _
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.log_im, Complex.ofReal_im,
    zero_mul, add_zero]
  rcases lt_or_ge x 0 with hx | hx
  · rw [min_eq_left hx.le, Complex.arg_ofReal_of_neg hx, mul_comm]
  · rw [min_eq_right hx, Complex.arg_ofReal_of_nonneg hx, mul_zero, mul_zero]

private theorem step_real_im {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (step a (x : ℂ)).im = Real.pi * min 1 (max 0 (|x| - a)) := by
  simp only [step, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, logPrimitive_real_im]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_or_gt x a with hxa | hxa
    · rw [min_eq_right (by linarith : 0 ≤ x + a + 1),
        min_eq_right (by linarith : 0 ≤ x + a),
        min_eq_left (by linarith : x - a ≤ 0),
        min_eq_left (by linarith : x - a - 1 ≤ 0),
        max_eq_left (by linarith : x - a ≤ 0), min_eq_right zero_le_one]
      ring
    · rw [min_eq_right (by linarith : 0 ≤ x + a + 1),
        min_eq_right (by linarith : 0 ≤ x + a),
        min_eq_right (by linarith : 0 ≤ x - a),
        max_eq_right (by linarith : 0 ≤ x - a)]
      rcases le_or_gt x (a + 1) with h | h
      · rw [min_eq_left (by linarith : x - a - 1 ≤ 0),
          min_eq_right (by linarith : x - a ≤ 1)]
        ring
      · rw [min_eq_right (by linarith : 0 ≤ x - a - 1),
          min_eq_left (by linarith : 1 ≤ x - a)]
        ring
  · rw [abs_of_neg hx, min_eq_left (by linarith : x - a ≤ 0),
      min_eq_left (by linarith : x - a - 1 ≤ 0)]
    rcases le_or_gt (-x) a with hxa | hxa
    · rw [min_eq_right (by linarith : 0 ≤ x + a + 1),
        min_eq_right (by linarith : 0 ≤ x + a),
        max_eq_left (by linarith : -x - a ≤ 0), min_eq_right zero_le_one]
      ring
    · rw [min_eq_left (by linarith : x + a ≤ 0),
        max_eq_right (by linarith : 0 ≤ -x - a)]
      rcases le_or_gt (-x) (a + 1) with h | h
      · rw [min_eq_right (by linarith : 0 ≤ x + a + 1),
          min_eq_right (by linarith : -x - a ≤ 1)]
        ring
      · rw [min_eq_left (by linarith : x + a + 1 ≤ 0),
          min_eq_left (by linarith : 1 ≤ -x - a)]
        ring

private theorem upperMap_norm_plateau {x : ℝ} {n : ℕ}
    (hpast : ∀ m < n, threshold m + 1 ≤ |x|) (hfuture : |x| ≤ threshold n) :
    ‖upperMap (x : ℂ)‖ = (1 / 2 : ℝ) ^ n := by
  have hs : (∑' m, (step (threshold m) (x : ℂ)).im) = (n : ℝ) * Real.pi := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [show (∑ m ∈ Finset.range n, (step (threshold m) (x : ℂ)).im) =
          ∑ _m ∈ Finset.range n, Real.pi by
        apply Finset.sum_congr rfl
        intro m hm
        have h := hpast m (Finset.mem_range.mp hm)
        rw [step_real_im (threshold_pos m).le, max_eq_right (by linarith), min_eq_left (by linarith),
          mul_one]]
      simp [nsmul_eq_mul]
    · intro m hm
      have hmn : n ≤ m := by simpa using hm
      have h := hfuture.trans (threshold_strictMono.monotone hmn)
      rw [step_real_im (threshold_pos m).le, max_eq_left (by linarith), min_eq_right zero_le_one,
        mul_zero]
  rw [upperMap_norm, phase_im (closedUpper_real x), hs, Complex.ofReal_im, zero_add]
  have hcoef : Real.log 2 / Real.pi * ((n : ℝ) * Real.pi) = (n : ℝ) * Real.log 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hcoef, neg_mul_eq_mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  simp [one_div]

private theorem upperMap_norm_long {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (2 * threshold n) (3 * threshold n)) :
    ‖upperMap (x : ℂ)‖ = (1 / 2 : ℝ) ^ (n+1) := by
  have hx0 : 0 ≤ x := by linarith [hx.1, threshold_pos n]
  apply upperMap_norm_plateau
  · intro m hm
    have hmn := threshold_strictMono.monotone (show m ≤ n by omega)
    rw [abs_of_nonneg hx0]
    linarith [hx.1, threshold_min n]
  · rw [abs_of_nonneg hx0, threshold_succ]
    linarith [hx.2, threshold_pos n]

private theorem phase_im_ramp {n : ℕ} {x : ℝ}
    (hx : |x| ∈ Icc (threshold n) (threshold n + 1)) :
    (phase (x : ℂ)).im = Real.log 2 * ((n : ℝ) + (|x| - threshold n)) := by
  have hs : (∑' m, (step (threshold m) (x : ℂ)).im) =
      (n : ℝ) * Real.pi + Real.pi * (|x| - threshold n) := by
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · rw [Finset.sum_range_succ, step_real_im (threshold_pos n).le,
        max_eq_right (by linarith [hx.1]), min_eq_right (by linarith [hx.2])]
      congr 1
      calc
        _ = ∑ _m ∈ Finset.range n, Real.pi := by
          apply Finset.sum_congr rfl
          intro m hm
          have hm' := threshold_strictMono.monotone (show m+1 ≤ n from Finset.mem_range.mp hm)
          rw [threshold_succ] at hm'
          have h : threshold m + 1 ≤ |x| := by linarith [threshold_min m, hx.1]
          rw [step_real_im (threshold_pos m).le, max_eq_right (by linarith), min_eq_left (by linarith),
            mul_one]
        _ = _ := by simp [nsmul_eq_mul]
    · intro m hm
      have hmn : n+1 ≤ m := by simpa using hm
      have h := threshold_strictMono.monotone hmn
      rw [threshold_succ] at h
      have ht : |x| ≤ threshold m := by linarith [hx.2, threshold_min n]
      rw [step_real_im (threshold_pos m).le, max_eq_left (by linarith), min_eq_right zero_le_one,
        mul_zero]
  rw [phase_im (closedUpper_real x), hs, Complex.ofReal_im, zero_add]
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem upperMap_real_classification (x : ℝ) :
    (∃ n : ℕ, ‖upperMap (x : ℂ)‖ = (1/2 : ℝ)^n) ∨
      ∃ n : ℕ, ∃ σ t : ℝ, |σ| = 1 ∧ t ∈ Icc 0 1 ∧ x = σ * (threshold n + t) := by
  by_cases h : ∃ n, |x| ∈ Icc (threshold n) (threshold n+1)
  · obtain ⟨n, hn⟩ := h
    right
    have ht : |x| - threshold n ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hn.1], by linarith [hn.2]⟩
    rcases le_or_gt 0 x with hx | hx
    · exact ⟨n, 1, _, abs_one, ht, by rw [abs_of_nonneg hx]; ring⟩
    · exact ⟨n, -1, _, by simp, ht, by rw [abs_of_neg hx]; ring⟩
  · left
    have hf : ∃ n, |x| ≤ threshold n :=
      (threshold_tendsto.eventually (eventually_ge_atTop |x|)).exists
    refine ⟨Nat.find hf, upperMap_norm_plateau ?_ (Nat.find_spec hf)⟩
    intro m hm
    have hm' : ¬ |x| ≤ threshold m := Nat.find_min hf hm
    exact le_of_not_ge fun ht ↦ h ⟨m, ⟨(lt_of_not_ge hm').le, ht⟩⟩

private theorem upperMap_polar (z : ℂ) :
    upperMap z = (‖upperMap z‖ : ℂ) * anglePoint (phase z).re := by
  rw [upperMap_norm, Complex.ofReal_exp, anglePoint, ← Complex.exp_add, upperMap]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private def realAngle (x : ℝ) : ℝ := Real.pi + 2 * Real.arctan x

private theorem realAngle_strictMono : StrictMono realAngle := by
  intro x y h
  have h' := Real.arctan_strictMono h
  unfold realAngle
  linarith

private theorem realAngle_mem (x : ℝ) : realAngle x ∈ Icc 0 (2 * Real.pi) := by
  exact ⟨by unfold realAngle; linarith [Real.neg_pi_div_two_lt_arctan x],
    by unfold realAngle; linarith [Real.arctan_lt_pi_div_two x]⟩

private theorem anglePoint_realAngle (x : ℝ) :
    anglePoint (realAngle x) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := by
  have hp : 0 < 1 + x^2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hn : Complex.normSq ((x : ℂ) + Complex.I) = 1 + x^2 := by
    simp [Complex.normSq_apply]
    ring
  apply Complex.ext
  · rw [anglePoint, Complex.exp_ofReal_mul_I_re, realAngle, Real.cos_add, Real.cos_pi,
      Real.sin_pi, zero_mul, sub_zero, neg_one_mul, Real.cos_two_mul, Real.cos_arctan,
      div_pow, hs, Complex.div_re, hn]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, zero_add, zero_sub,
      neg_mul, one_mul]
    field_simp
    <;> ring
  · rw [anglePoint, Complex.exp_ofReal_mul_I_im, realAngle, Real.sin_add, Real.cos_pi,
      Real.sin_pi, zero_mul, zero_add, neg_one_mul, Real.sin_two_mul, Real.sin_arctan,
      Real.cos_arctan, Complex.div_im, hn]
    have hs' : √(1 + x^2) * √(1 + x^2) = 1 + x^2 := by simpa [pow_two] using hs
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, zero_add, zero_sub,
      neg_mul, one_mul, mul_one]
    calc
      _ = -(2 * x / (√(1 + x^2) * √(1 + x^2))) := by ring
      _ = _ := by rw [hs']; ring

private theorem counterexample_realAngle (x : ℝ) :
    counterexample (anglePoint (realAngle x)) = upperMap (x : ℂ) := by
  have hd : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
  have hne : anglePoint (realAngle x) ≠ 1 := by
    rw [anglePoint_realAngle]
    intro h
    have hh := congrArg Complex.im ((div_eq_iff hd).mp h)
    norm_num at hh
  rw [counterexample, if_neg hne]
  congr 1
  rw [cayley, anglePoint_realAngle]
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden : 1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (anglePoint_realAngle x ▸ hne))
  field_simp [hd, hi, hden]
  ring

private theorem anglePoint_mem_closure (t : ℝ) : anglePoint t ∈ closure unitDisk := by
  rw [unitDisk, closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_exp_ofReal_mul_I t).le

private theorem disproof_of_boundary {γ F : ℝ → ℂ} {f : ℂ → ℂ}
    (hγ : IsRectifiableCurve γ) (hhol : DifferentiableOn ℂ f unitDisk)
    (hc : ContinuousOn f (closure unitDisk))
    (him : MapsTo f (frontier unitDisk) (γ '' Icc 0 1))
    (htrace : F = f ∘ anglePoint)
    (hvar : ¬ BoundedVariationOn F (Icc 0 (2 * Real.pi))) :
    ¬ (type_of% @OMA.S_mo_239269.main) := by
  intro h
  have hcompact : IsCompact (closure unitDisk) :=
    (Metric.isBounded_ball : Bornology.IsBounded unitDisk).isCompact_closure
  have hb : Bornology.IsBounded (f '' unitDisk) :=
    (hcompact.image_of_continuousOn hc).isBounded.subset
      (Set.image_mono subset_closure)
  obtain ⟨g, heq, hgc, hgac⟩ := h γ f hγ hhol hb (by
    intro z ζ hz hζ hlim
    have hζc := frontier_subset_closure hζ
    refine ⟨id, f ζ, strictMono_id, him hζ, ?_⟩
    exact (hc ζ hζc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hlim
        (Eventually.of_forall fun n ↦ subset_closure (hz n))))
  have heq' := heq.of_subset_closure hgc hc subset_closure
    (Subset.rfl : closure unitDisk ⊆ closure unitDisk)
  have hfun : (fun t : ℝ ↦ g (Complex.exp ((t : ℂ) * Complex.I))) = F := by
    rw [htrace]
    funext t
    exact heq' (anglePoint_mem_closure t)
  rw [hfun] at hgac
  have hp : 0 ≤ 2 * Real.pi := by positivity
  exact hvar (by simpa only [uIcc_of_le hp] using hgac.boundedVariationOn)

private theorem cayley_im (z : ℂ) :
    (cayley z).im = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [cayley, Complex.div_im, ← sub_div, Complex.sq_norm]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  congr 1
  rw [Complex.normSq_apply]
  ring

private theorem counterexample_holomorphic : DifferentiableOn ℂ counterexample unitDisk := by
  have hne (z : ℂ) (hz : z ∈ unitDisk) : z ≠ 1 := by
    intro h
    subst z
    simpa [unitDisk, mem_ball_zero_iff] using hz
  have hdiff : DifferentiableOn ℂ cayley unitDisk := by
    intro z hz
    unfold cayley
    exact (DifferentiableAt.fun_div (by fun_prop) (by fun_prop)
      (sub_ne_zero.mpr (hne z hz).symm)).differentiableWithinAt
  have hmap : MapsTo cayley unitDisk upper := by
    intro z hz
    have hn := mem_ball_zero_iff.mp hz
    have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hne z hz).symm)
    change 0 < (cayley z).im
    rw [cayley_im]
    exact div_pos (by nlinarith [norm_nonneg z]) hd
  exact (upperMap_diff.comp hdiff hmap).congr (by
    intro z hz
    simp [counterexample, hne z hz])

private theorem counterexample_continuous : ContinuousOn counterexample (closure unitDisk) := by
  have hmap (z : ℂ) (hz : z ∈ closure unitDisk) : cayley z ∈ closedUpper := by
    change 0 ≤ (cayley z).im
    rw [cayley_im]
    have hn : ‖z‖ ≤ 1 := by simpa [unitDisk, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] using hz
    exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)
  intro z hz
  by_cases h : z = 1
  · subst z
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨R, hR, hsmall⟩ := upperMap_small hε
    refine ⟨min 1 R⁻¹, lt_min zero_lt_one (inv_pos.mpr hR), fun w hw hd ↦ ?_⟩
    by_cases hw1 : w = 1
    · simpa [hw1] using hε
    have hd' : ‖1 - w‖ < min 1 R⁻¹ := by simpa [dist_eq_norm, norm_sub_rev] using hd
    have hnum : 1 ≤ ‖1 + w‖ := by
      have ht := norm_sub_le (1 + w) (w - 1)
      rw [show 1 + w - (w - 1) = (2 : ℂ) by ring, norm_sub_rev w 1] at ht
      have hh : ‖1 - w‖ < 1 := hd'.trans_le (min_le_left _ _)
      norm_num at ht
      linarith
    have hlarge : R < ‖cayley w‖ := by
      rw [cayley, norm_div, norm_mul, Complex.norm_I, one_mul,
        lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1)))]
      refine lt_of_lt_of_le ?_ hnum
      have ht := mul_lt_mul_of_pos_left (hd'.trans_le (min_le_right _ _)) hR
      simpa [mul_inv_cancel₀ hR.ne'] using ht
    simpa [counterexample, hw1] using hsmall (cayley w) (hmap w hw) hlarge
  · have hmem : ({1} : Set ℂ)ᶜ ∈ 𝓝 z :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h)
    rw [← continuousWithinAt_inter hmem]
    have hc : ContinuousAt cayley z := by
      unfold cayley
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr (Ne.symm h))
    have hm : MapsTo cayley (closure unitDisk ∩ ({1} : Set ℂ)ᶜ) closedUpper :=
      fun w hw ↦ hmap w hw.1
    refine ((upperMap_continuous _ (hmap z hz)).comp hc.continuousWithinAt hm).congr ?_ ?_
    · intro w hw
      simp [counterexample, (show w ≠ 1 by simpa using hw.2)]
    · simp [counterexample, h]

private theorem counterexample_boundary_classification {z : ℂ} (hz : z ∈ frontier unitDisk) :
    counterexample z = 0 ∨ (∃ n : ℕ, ‖counterexample z‖ = (1/2 : ℝ)^n) ∨
      ∃ n : ℕ, ∃ σ t : ℝ, |σ| = 1 ∧ t ∈ Icc 0 1 ∧
        counterexample z = upperMap ((σ * (threshold n + t) : ℝ) : ℂ) := by
  by_cases h : z = 1
  · exact Or.inl (by simp [counterexample, h])
  right
  have hn : ‖z‖ = 1 := by
    simpa only [unitDisk, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] using hz
  have hi : (cayley z).im = 0 := by rw [cayley_im, hn]; simp
  have he : cayley z = ((cayley z).re : ℂ) := Complex.ext (by simp) (by simp [hi])
  rw [counterexample, if_neg h, he]
  rcases upperMap_real_classification (cayley z).re with hc | ⟨n, σ, t, hσ, ht, hEq⟩
  · exact Or.inl hc
  · exact Or.inr ⟨n, σ, t, hσ, ht, congrArg (fun x : ℝ ↦ upperMap (x : ℂ)) hEq⟩

open scoped ENNReal in
private theorem variation_tsum_le {E : Type*} [NormedAddCommGroup E] {f : ℕ → ℝ → E} {s : Set ℝ}
    (hf : ∀ x ∈ s, Summable (fun n ↦ f n x)) :
    eVariationOn (fun x ↦ ∑' n, f n x) s ≤ ∑' n, eVariationOn (f n) s := by
  apply iSup_le
  rintro ⟨k, ⟨u, hu, hus⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range k, ∑' n, edist (f n (u (i+1))) (f n (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [edist_eq_enorm_sub]
      rw [← (hf _ (hus _)).tsum_sub (hf _ (hus _))]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∑ i ∈ Finset.range k, edist (f n (u (i+1))) (f n (u i)) :=
      (Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun _ ↦ eVariationOn.sum_le hu hus

private theorem lipschitz_exp_I (q : ℝ) :
    LipschitzOnWith (Real.exp (-q)).toNNReal (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      {z | q ≤ z.im} := by
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      (Complex.exp (Complex.I * z) * Complex.I) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul Complex.I).cexp
  refine (convex_halfSpace_im_ge q).lipschitzOnWith_of_nnnorm_deriv_le
    (fun z _ ↦ (hd z).differentiableAt) (fun z hz ↦ ?_)
  rw [(hd z).deriv, nnnorm_mul, Complex.nnnorm_I, mul_one]
  apply NNReal.coe_le_coe.mp
  change ‖Complex.exp (Complex.I * z)‖ ≤ ((Real.exp (-q)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.norm_exp]
  simpa [Complex.mul_re] using Real.exp_le_exp.mpr (neg_le_neg hz)

open scoped ENNReal

private theorem variation_le_add {E F G : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] [PseudoEMetricSpace G]
    {f : ℝ → E} {g : ℝ → F} {h : ℝ → G} {s : Set ℝ}
    (H : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ edist (g x) (g y) + edist (h x) (h y)) :
    eVariationOn f s ≤ eVariationOn g s + eVariationOn h s := by
  apply iSup_le
  rintro ⟨k, ⟨u, hu, hus⟩⟩
  refine (Finset.sum_le_sum (fun i _ ↦ H _ (hus _) _ (hus _))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private theorem variation_add_le {f g : ℝ → ℝ} {s : Set ℝ} :
    eVariationOn (fun x ↦ f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply variation_le_add
  intro x _ y _
  simp only [edist_eq_enorm_sub]
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  exact enorm_add_le _ _

private theorem variation_sub_le {f g : ℝ → ℝ} {s : Set ℝ} :
    eVariationOn (fun x ↦ f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply variation_le_add
  intro x _ y _
  simp only [edist_eq_enorm_sub]
  rw [show f x - g x - (f y - g y) = (f x - f y) + -(g x - g y) by ring]
  exact (enorm_add_le _ _).trans_eq (by rw [enorm_neg])

private theorem variation_mono_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) (h : f b - f a ≤ c) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal c := by
  have hv := hf.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at hv
  exact hv.le.trans (ENNReal.ofReal_mono h)

private theorem variation_anti_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) (h : f a - f b ≤ c) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal c := by
  have he : eVariationOn f (Icc a b) = eVariationOn (fun x ↦ -f x) (Icc a b) := by
    unfold eVariationOn
    simp only [edist_neg_neg]
  rw [he]
  apply variation_mono_le hab (fun _ hx _ hy hxy ↦ neg_le_neg (hf hx hy hxy))
  linarith

private theorem variation_mulLog_le :
    eVariationOn (fun t : ℝ ↦ t * Real.log t) (Icc 0 1) ≤ ENNReal.ofReal 2 := by
  let b := Real.exp (-1)
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hbval : -1 ≤ b * Real.log b := by linarith [Real.self_sub_one_le_mul_log hb0]
  rw [← Icc_union_Icc_eq_Icc hb0 hb1, eVariationOn.union _
    ⟨right_mem_Icc.mpr hb0, fun _ hx ↦ hx.2⟩
    ⟨left_mem_Icc.mpr hb1, fun _ hx ↦ hx.1⟩]
  have h₁ := variation_anti_le hb0 Real.mul_log_strictAntiOn.antitoneOn
    (by simpa using (show 0 - b * Real.log b ≤ 1 by linarith))
  have h₂ := variation_mono_le hb1
    (Real.mul_log_strictMonoOn.monotoneOn.mono Icc_subset_Ici_self)
    (by simpa using (show 0 - b * Real.log b ≤ 1 by linarith))
  exact (add_le_add h₁ h₂).trans_eq (by norm_num)

private theorem variation_smoothStep_le {a : ℝ} (ha : 16 ≤ a) :
    eVariationOn (fun t : ℝ ↦ (2*a+t+1) * Real.log (2*a+t+1) -
      (2*a+t) * Real.log (2*a+t)) (Icc 0 1) ≤ ENNReal.ofReal 1 := by
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ ↦ (2*a+u+1) * Real.log (2*a+u+1) -
        (2*a+u) * Real.log (2*a+u))
        (Real.log (2*a+t+1) - Real.log (2*a+t)) t := by
    have hp : 0 < 2*a+t := by linarith [ht.1]
    have h₁ := (Real.hasDerivAt_mul_log (by linarith : 2*a+t+1 ≠ 0)).comp t
      (((hasDerivAt_id t).const_add (2*a)).add_const 1)
    have h₂ := (Real.hasDerivAt_mul_log hp.ne').comp t ((hasDerivAt_id t).const_add (2*a))
    simpa [Function.comp_def, Pi.sub_def] using h₁.sub h₂
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ (2*a+t+1) * Real.log (2*a+t+1) -
      (2*a+t) * Real.log (2*a+t)) (Icc 0 1) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht ↦ (hder t ht).differentiableAt) (fun t ht ↦ ?_)
    rw [(hder t ht).deriv]
    apply NNReal.coe_le_coe.mp
    change |Real.log (2*a+t+1) - Real.log (2*a+t)| ≤ 1
    have hp : 1 ≤ 2*a+t := by linarith [ht.1]
    have hp' : 0 < 2*a+t := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp' (by linarith))),
      ← Real.log_div (by linarith : 2*a+t+1 ≠ 0) hp'.ne']
    have hr : (2*a+t+1)/(2*a+t) ≤ 2 :=
      (div_le_iff₀ hp').mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2*a+t+1) hp')]
  simpa using hlip.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))

private theorem variation_current_le (n : ℕ) :
    eVariationOn (fun t : ℝ ↦ (step (threshold n) ((threshold n+t : ℝ) : ℂ)).re)
      (Icc 0 1) ≤ ENNReal.ofReal 5 := by
  let a := threshold n
  let g : ℝ → ℝ := fun t ↦ t * Real.log t
  let h : ℝ → ℝ := fun t ↦ (2*a+t+1) * Real.log (2*a+t+1) - (2*a+t) * Real.log (2*a+t)
  have he : ∀ t : ℝ, (step a ((a+t : ℝ) : ℂ)).re = h t - g t - g (1-t) := by
    intro t
    rw [step_real_re]
    have h₁ : a+t+a = 2*a+t := by ring
    have h₂ : a+t-a = t := by ring
    rw [h₁, h₂]
    dsimp [g, h]
    rw [show t-1 = -(1-t) by ring, Real.log_neg_eq_log]
    ring
  have hv : eVariationOn (fun t : ℝ ↦ g (1-t)) (Icc 0 1) ≤ ENNReal.ofReal 2 := by
    refine (eVariationOn.comp_le_of_antitoneOn g (fun t : ℝ ↦ 1-t)
      (fun _ _ _ _ hxy ↦ by dsimp; linarith) ?_).trans variation_mulLog_le
    intro t ht
    exact ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩
  change eVariationOn (fun t : ℝ ↦ (step a ((a+t : ℝ) : ℂ)).re) _ ≤ _
  rw [eVariationOn.congr (fun t _ ↦ he t)]
  exact (variation_sub_le.trans (add_le_add
    (variation_sub_le.trans (add_le_add (variation_smoothStep_le (threshold_min n))
      variation_mulLog_le)) hv)).trans_eq (by norm_num)

private theorem variation_past_le {m n : ℕ} (hmn : m < n) :
    eVariationOn (fun t : ℝ ↦ (step (threshold m) ((threshold n+t : ℝ) : ℂ)).re)
      (Icc 0 1) ≤ ENNReal.ofReal 3 := by
  have hm : 4 * threshold m ≤ threshold n := by
    rw [← threshold_succ]
    exact threshold_strictMono.monotone (by omega)
  have hg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      threshold m + 1 ≤ 3 * (threshold n + t) / 5 := by
    linarith [ht.1, threshold_min m]
  have h₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < threshold n + t := by
    linarith [ht.1, threshold_min n]
  refine variation_anti_le zero_le_one (fun x hx y _ hxy ↦ ?_) ?_
  · exact step_real_re_past_antitone (threshold_pos m).le
      (by linarith [hg hx, h₀ x hx]) (by linarith)
  have h₁ := step_real_re_past (threshold_pos m).le (h₀ 0 (by simp)) (hg (t := 0) (by simp))
  have h₂ := step_real_re_past (threshold_pos m).le (h₀ 1 (by simp)) (hg (t := 1) (by simp))
  linarith [h₁.2, h₂.1]

private theorem variation_future_le (n j : ℕ) :
    eVariationOn (fun t : ℝ ↦ (step (threshold (j+(n+1))) ((threshold n+t : ℝ) : ℂ)).re)
      (Icc 0 1) ≤ ENNReal.ofReal (2 * (1/4 : ℝ)^j) := by
  let a := threshold n
  let b := threshold (j+(n+1))
  have ha : 16 ≤ a := threshold_min n
  have hb : 4*a ≤ b := by
    rw [← threshold_succ]
    exact threshold_strictMono.monotone (by omega)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < a+t := by linarith [ht.1]
  have htlt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 2*(a+t) < b := by
    linarith [ht.2]
  have hq : (1/4 : ℝ)^j * b = 4*a := by
    have he : b = (4 : ℝ)^j * (4*a) := by
      rw [← threshold_succ]
      dsimp [b, threshold]
      rw [show j+(n+1)+2 = j+(n+1+2) by omega, pow_add]
    rw [he, ← mul_assoc, ← mul_pow]
    norm_num
  have hmag (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |(step b ((a+t : ℝ) : ℂ)).re| ≤ (1/4 : ℝ)^j := by
    refine (Complex.abs_re_le_norm _).trans ((step_small (closedUpper_real (a+t))
      (threshold_pos _) (by
        change 2 * ‖((a+t : ℝ) : ℂ)‖ < b
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp t ht)]
        exact htlt t ht)).trans ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp t ht),
      div_le_iff₀ (show 0 < b from threshold_pos _), hq]
    linarith [ht.2]
  change eVariationOn (fun t : ℝ ↦ (step b ((a+t : ℝ) : ℂ)).re) _ ≤ _
  refine variation_mono_le zero_le_one (fun x hx y hy hxy ↦ ?_) ?_
  · exact step_real_re_future (threshold_pos _).le (hp x hx) (by linarith)
      (by linarith [htlt y hy, hp y hy])
  have h₁ := (abs_le.mp (hmag 0 (by simp))).1
  have h₂ := (abs_le.mp (hmag 1 (by simp))).2
  linarith

private theorem ennreal_tsum_split (V : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ m ∈ Finset.range k, V m) + (∑' j, V (j+k)) = ∑' m, V m := by
  have h := ENNReal.sum_add_tsum_compl (Finset.range k) V
  have he := (notMemRangeEquiv k).symm.tsum_eq (fun m : {i // i ∉ Finset.range k} ↦ V m)
  change (∑ i ∈ Finset.range k, V i) + (∑' i : {i // i ∉ Finset.range k}, V i) =
    ∑' i, V i at h
  rw [← he] at h
  exact h

private theorem variation_sum_re_le (n : ℕ) :
    eVariationOn (fun t : ℝ ↦ ∑' m, (step (threshold m) ((threshold n+t : ℝ) : ℂ)).re)
      (Icc 0 1) ≤ ENNReal.ofReal (3 * (n : ℝ) + 8) := by
  let V := fun m : ℕ ↦ eVariationOn
      (fun t : ℝ ↦ (step (threshold m) ((threshold n+t : ℝ) : ℂ)).re) (Icc 0 1)
  refine (variation_tsum_le (fun t _ ↦ Complex.reCLM.summable
    (summable_steps (closedUpper_real (threshold n+t))))).trans ?_
  change (∑' m, V m) ≤ _
  rw [← ennreal_tsum_split V (n+1), Finset.sum_range_succ]
  have h₁ : (∑ m ∈ Finset.range n, V m) ≤ ENNReal.ofReal (3 * (n : ℝ)) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range n, ENNReal.ofReal 3 :=
        Finset.sum_le_sum fun m hm ↦ variation_past_le (Finset.mem_range.mp hm)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num)]
        simp [nsmul_eq_mul, mul_comm]
  have h₂ : V n ≤ ENNReal.ofReal 5 := variation_current_le n
  have H : Summable (fun j : ℕ ↦ 2 * (1/4 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have h₃ : (∑' j, V (j+(n+1))) ≤ ENNReal.ofReal 3 := by
    refine (ENNReal.tsum_le_tsum (variation_future_le n)).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) H,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_mono (by norm_num)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  congr 1
  ring

private theorem phase_re_neg (x : ℝ) : (phase ((-x : ℝ) : ℂ)).re = -(phase (x : ℂ)).re := by
  have h (n : ℕ) : (step (threshold n) ((-x : ℝ) : ℂ)).re = -(step (threshold n) (x : ℂ)).re := by
    rw [step_real_re, step_real_re]
    generalize threshold n = a
    rw [show -x+a+1 = -(x-a-1) by ring, show -x+a = -(x-a) by ring,
      show -x-a = -(x+a) by ring, show -(x+a)-1 = -(x+a+1) by ring]
    simp only [Real.log_neg_eq_log]
    ring
  rw [phase_re_real, phase_re_real]
  simp_rw [h]
  rw [tsum_neg]
  ring

private theorem variation_phase_re_le (n : ℕ) :
    eVariationOn (fun t : ℝ ↦ (phase ((threshold n+t : ℝ) : ℂ)).re)
      (Icc 0 1) ≤ ENNReal.ofReal (3 * (n : ℝ) + 9) := by
  let c := Real.log 2 / Real.pi
  let S := fun t : ℝ ↦ ∑' m, (step (threshold m) ((threshold n+t : ℝ) : ℂ)).re
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.pi_gt_three])
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ c*t) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc]
    simpa using mul_le_mul_of_nonneg_right hc' (abs_nonneg (x-y))
  have h₁ : eVariationOn (fun t : ℝ ↦ threshold n+t) (Icc 0 1) ≤ ENNReal.ofReal 1 :=
    variation_mono_le zero_le_one (fun x _ y _ hxy ↦ add_le_add_right hxy _) (by linarith)
  have h₂ : eVariationOn (fun t : ℝ ↦ c*S t) (Icc 0 1) ≤ ENNReal.ofReal (3*(n : ℝ)+8) := by
    have H := hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ S (Icc (0 : ℝ) 1))
    simp only [ENNReal.coe_one, one_mul] at H
    exact H.trans (variation_sum_re_le n)
  rw [eVariationOn.congr (fun t _ ↦ phase_re_real (threshold n+t))]
  refine (variation_add_le.trans (add_le_add h₁ h₂)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
  congr 1
  ring

private def transitionArc (n : ℕ) (σ t : ℝ) : ℂ :=
  upperMap ((σ * (threshold n+t) : ℝ) : ℂ)

private theorem variation_transition_le (n : ℕ) (σ : ℝ) (hσ : |σ| = 1) :
    eVariationOn (transitionArc n σ) (Icc 0 1) ≤
      ENNReal.ofReal (20 * ((n : ℝ)+1) * (1/2 : ℝ)^n) := by
  let G := fun t : ℝ ↦ phase ((σ * (threshold n+t) : ℝ) : ℂ)
  let P := fun t : ℝ ↦ (phase ((threshold n+t : ℝ) : ℂ)).re
  let Q := fun t : ℝ ↦ Real.log 2 * ((n : ℝ)+t)
  have hre (t : ℝ) : (G t).re = σ * P t := by
    rcases abs_eq_abs.mp (hσ.trans abs_one.symm) with h | h
    · simp [G, P, h]
    · simp only [G, P, h, neg_one_mul]
      exact phase_re_neg _
  have him (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (G t).im = Q t := by
    have hm : |σ * (threshold n+t)| = threshold n+t := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [threshold_min n, ht.1])]
    change (phase ((σ * (threshold n+t) : ℝ) : ℂ)).im = Q t
    rw [phase_im_ramp (n := n) (by rw [hm]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      hm]
    congr 2
    ring
  have hG : eVariationOn G (Icc 0 1) ≤ ENNReal.ofReal (20 * ((n : ℝ)+1)) := by
    have hdist : eVariationOn G (Icc 0 1) ≤ eVariationOn P (Icc 0 1) + eVariationOn Q (Icc 0 1) := by
      apply variation_le_add
      intro x hx y hy
      simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add
        (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_mono
      have h := Complex.norm_le_abs_re_add_abs_im (G x - G y)
      rw [Complex.sub_re, Complex.sub_im, hre x, hre y, him x hx, him y hy,
        ← mul_sub, abs_mul, hσ, one_mul] at h
      exact h
    have hq : eVariationOn Q (Icc 0 1) ≤ ENNReal.ofReal 1 := by
      apply variation_mono_le zero_le_one
      · intro x _ y _ hxy
        exact mul_le_mul_of_nonneg_left (add_le_add_right hxy _) (by positivity)
      · dsimp [Q]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine hdist.trans ((add_le_add (variation_phase_re_le n) hq).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_mono (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let q := (n : ℝ) * Real.log 2
  have hm : MapsTo G (Icc 0 1) {z | q ≤ z.im} := by
    intro t ht
    change q ≤ (G t).im
    rw [him t ht]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1] : (n : ℝ) ≤ n+t)
      (by positivity) |>.trans_eq (mul_comm _ _)
  have hexp : Real.exp (-q) = (1/2 : ℝ)^n := by
    simp [q, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)), inv_pow, one_div]
  refine ((lipschitz_exp_I q).comp_eVariationOn_le hm).trans
    (mul_le_mul_right hG _) |>.trans_eq ?_
  rw [ENNReal.ofNNReal_toNNReal, hexp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem path_variation_ofLine {f : ℝ → ℂ} {x y : ℂ}
    (hc : ContinuousOn f (Icc 0 1)) (hx : f 0 = x) (hy : f 1 = y) :
    eVariationOn (Path.ofLine hc hx hy).extend (Icc 0 1) = eVariationOn f (Icc 0 1) := by
  apply eVariationOn.congr
  intro t ht
  rw [Path.extend_apply _ ht]
  rfl

private theorem path_variation_trans {x y z : ℂ} (p : Path x y) (q : Path y z) :
    eVariationOn (p.trans q).extend (Icc 0 1) ≤
      eVariationOn p.extend (Icc 0 1) + eVariationOn q.extend (Icc 0 1) := by
  nth_rw 1 [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)]
  rw [eVariationOn.union _ ⟨by norm_num, fun _ ht ↦ ht.2⟩ ⟨by norm_num, fun _ ht ↦ ht.1⟩]
  apply add_le_add
  · rw [eVariationOn.congr (g := p.extend ∘ fun t : ℝ ↦ 2*t)
        (fun t ht ↦ Path.extend_trans_of_le_half p q ht.2)]
    apply eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ h ↦ by linarith)
    intro t ht
    exact ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩
  · rw [eVariationOn.congr (g := q.extend ∘ fun t : ℝ ↦ 2*t-1)
        (fun t ht ↦ Path.extend_trans_of_half_le p q ht.1)]
    apply eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ h ↦ by linarith)
    intro t ht
    exact ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩

private theorem path_variation_symm_le {x y : ℂ} (p : Path x y) :
    eVariationOn p.symm.extend (Icc 0 1) ≤ eVariationOn p.extend (Icc 0 1) := by
  rw [eVariationOn.congr (g := p.extend ∘ fun t : ℝ ↦ 1-t)
      (fun t _ ↦ p.extend_symm_apply t)]
  apply eVariationOn.comp_le_of_antitoneOn _ _ (fun _ _ _ _ h ↦ by linarith)
  intro t ht
  exact ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩

private def ray (z : ℂ) : Path 0 z :=
  Path.ofLine (f := fun t : ℝ ↦ t • z) (by fun_prop) (zero_smul ℝ _) (one_smul ℝ _)

private theorem path_variation_ray_le (z : ℂ) :
    eVariationOn (ray z).extend (Icc 0 1) ≤ ENNReal.ofReal ‖z‖ := by
  have h : LipschitzWith ‖z‖₊ (fun t : ℝ ↦ t • z) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm, coe_nnnorm, mul_comm]
  rw [ray, path_variation_ofLine]
  have H := h.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
  rw [ofReal_norm]
  simpa [enorm_eq_nnnorm] using H

private def pathLoop {x y : ℂ} (p : Path x y) : Path (0 : ℂ) 0 :=
  ((ray x).trans p).trans (ray y).symm

private theorem pathLoop_range {x y : ℂ} (p : Path x y) : range p ⊆ range (pathLoop p) := by
  rw [pathLoop, Path.trans_range, Path.trans_range]
  exact subset_union_right.trans subset_union_left

private theorem path_variation_loop_le {x y : ℂ} (p : Path x y) {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    eVariationOn (pathLoop p).extend (Icc 0 1) ≤
      eVariationOn p.extend (Icc 0 1) + ENNReal.ofReal (2*R) := by
  have hR := (norm_nonneg x).trans hx
  unfold pathLoop
  refine (path_variation_trans _ _).trans (add_le_add (path_variation_trans _ _) (path_variation_symm_le _))
    |>.trans (add_le_add (add_le_add ((path_variation_ray_le x).trans (ENNReal.ofReal_mono hx)) le_rfl)
      ((path_variation_ray_le y).trans (ENNReal.ofReal_mono hy))) |>.trans_eq ?_
  rw [two_mul, ENNReal.ofReal_add hR hR]
  ac_rfl

private def levelRadius (n : ℕ) : ℝ := (1/2 : ℝ)^n

private def circleTrace (n : ℕ) (t : ℝ) : ℂ :=
  (levelRadius n : ℂ) * anglePoint (2*Real.pi*t-Real.pi)

private def circlePath (n : ℕ) : Path (circleTrace n 0) (circleTrace n 1) :=
  Path.ofLine (f := circleTrace n) (by unfold circleTrace anglePoint; fun_prop) rfl rfl

private theorem circleTrace_norm (n : ℕ) (t : ℝ) : ‖circleTrace n t‖ = levelRadius n := by
  have hp : 0 ≤ levelRadius n := by unfold levelRadius; positivity
  rw [circleTrace, anglePoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem circlePath_covers (n : ℕ) {z : ℂ} (hz : ‖z‖ = levelRadius n) :
    z ∈ range (circlePath n) := by
  let t := (Complex.arg z + Real.pi)/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [Complex.arg_le_pi z])⟩
  refine ⟨⟨t, ht⟩, ?_⟩
  change circleTrace n t = z
  have he : 2*Real.pi*t-Real.pi = Complex.arg z := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [circleTrace, he, ← hz]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem variation_circle_le (n : ℕ) :
    eVariationOn (circlePath n).extend (Icc 0 1) ≤ ENNReal.ofReal (8*levelRadius n) := by
  let v : ℝ → ℝ := fun t ↦ 2*Real.pi*t-Real.pi
  have hv : eVariationOn v (Icc 0 1) ≤ ENNReal.ofReal 8 := by
    apply variation_mono_le zero_le_one
    · intro x _ y _ hxy
      dsimp [v]
      gcongr <;> positivity
    · dsimp [v]
      linarith [Real.pi_lt_four]
  have hv' : eVariationOn (fun t ↦ (v t : ℂ)) (Icc 0 1) ≤ ENNReal.ofReal 8 := by
    have H := Complex.isometry_ofReal.lipschitz.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ v (Icc (0 : ℝ) 1))
    simpa only [ENNReal.coe_one, one_mul, Function.comp_def] using H.trans (by simpa using hv)
  have hangle : eVariationOn (anglePoint ∘ v) (Icc 0 1) ≤ ENNReal.ofReal 8 := by
    have H := (lipschitz_exp_I 0).comp_eVariationOn_le (g := fun t ↦ (v t : ℂ))
      (s := Icc 0 1) (fun t _ ↦ by simp)
    have H' : eVariationOn (anglePoint ∘ v) (Icc 0 1) ≤
        eVariationOn (fun t ↦ (v t : ℂ)) (Icc 0 1) := by
      simpa [anglePoint, Function.comp_def, mul_comm Complex.I] using H
    exact H'.trans hv'
  rw [circlePath, path_variation_ofLine]
  have hp : 0 ≤ levelRadius n := by unfold levelRadius; positivity
  have H := (lipschitzWith_smul (β := ℂ) (levelRadius n : ℂ)).lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ (anglePoint ∘ v) (Icc (0 : ℝ) 1))
  have H' : (‖(levelRadius n : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (levelRadius n) := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  change eVariationOn (circleTrace n) (Icc 0 1) ≤ _
  refine H.trans (mul_le_mul_right hangle _) |>.trans_eq ?_
  rw [H', ← ENNReal.ofReal_mul hp, mul_comm]

private theorem transitionArc_continuous (n : ℕ) (σ : ℝ) :
    ContinuousOn (transitionArc n σ) (Icc 0 1) :=
  upperMap_continuous.comp (by fun_prop) (fun t _ ↦ closedUpper_real (σ*(threshold n+t)))

private def arcPath (n : ℕ) (σ : ℝ) : Path (transitionArc n σ 0) (transitionArc n σ 1) :=
  Path.ofLine (transitionArc_continuous n σ) rfl rfl

private theorem arc_norm_le (n : ℕ) (σ : ℝ) (hσ : |σ| = 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖transitionArc n σ t‖ ≤ levelRadius n := by
  have ha : |σ * (threshold n+t)| = threshold n+t := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [threshold_min n, ht.1])]
  have him := phase_im_ramp (n := n) (x := σ*(threshold n+t))
    (by rw [ha]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [transitionArc, upperMap_norm, him, ha]
  have hR : levelRadius n = Real.exp (-((n : ℝ) * Real.log 2)) := by
    simp [levelRadius, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)), inv_pow, one_div]
  rw [hR, Real.exp_le_exp]
  have := mul_nonneg (show 0 ≤ Real.log 2 by positivity) ht.1
  nlinarith

private def levelLoop (n : ℕ) : Path (0 : ℂ) 0 :=
  ((pathLoop (circlePath n)).trans (pathLoop (arcPath n 1))).trans (pathLoop (arcPath n (-1)))

private theorem variation_levelLoop_le (n : ℕ) :
    eVariationOn (levelLoop n).extend (Icc 0 1) ≤
      ENNReal.ofReal (60 * ((n : ℝ)+1) * levelRadius n) := by
  let r := levelRadius n
  have hr : 0 ≤ r := by unfold r levelRadius; positivity
  have h₁ : eVariationOn (pathLoop (circlePath n)).extend (Icc 0 1) ≤ ENNReal.ofReal (10*r) := by
    refine (path_variation_loop_le _ (circleTrace_norm n 0).le (circleTrace_norm n 1).le).trans
      (add_le_add (variation_circle_le n) le_rfl) |>.trans_eq ?_
    change ENNReal.ofReal (8*r) + ENNReal.ofReal (2*r) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have h₂ (σ : ℝ) (hs : |σ| = 1) :
      eVariationOn (pathLoop (arcPath n σ)).extend (Icc 0 1) ≤
        ENNReal.ofReal ((20*((n : ℝ)+1)+2)*r) := by
    have ha : eVariationOn (arcPath n σ).extend (Icc 0 1) ≤
        ENNReal.ofReal (20*((n : ℝ)+1)*r) := by
      rw [arcPath, path_variation_ofLine]
      exact variation_transition_le n σ hs
    refine (path_variation_loop_le _ (arc_norm_le n σ hs (by simp)) (arc_norm_le n σ hs (by simp))).trans
      (add_le_add ha le_rfl) |>.trans_eq ?_
    change ENNReal.ofReal (20*((n : ℝ)+1)*r) + ENNReal.ofReal (2*r) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  unfold levelLoop
  refine (path_variation_trans _ _).trans (add_le_add (path_variation_trans _ _) le_rfl) |>.trans
    (add_le_add (add_le_add h₁ (h₂ 1 (by norm_num))) (h₂ (-1) (by norm_num))) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_mono
  nlinarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) n)]

private theorem pack_loops (p : ℕ → Path (0 : ℂ) 0) (B : ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (hs : Summable B)
    (hvar : ∀ n, eVariationOn (p n).extend (Icc 0 1) ≤ ENNReal.ofReal (B n)) :
    ∃ γ : ℝ → ℂ, IsRectifiableCurve γ ∧ 0 ∈ γ '' Icc 0 1 ∧
      ∀ n, range (p n) ⊆ γ '' Icc 0 1 := by
  have hpos (n : ℕ) : 0 < levelRadius n := by unfold levelRadius; positivity
  have hR (n : ℕ) : levelRadius n = 2 * levelRadius (n+1) := by
    unfold levelRadius
    rw [pow_succ]
    ring
  have hanti : Antitone levelRadius := antitone_nat_of_succ_le fun n ↦ by
    linarith [hR n, (hpos (n+1)).le]
  let u := fun n (t : ℝ) ↦ t / levelRadius (n+1) - 1
  let F := fun n t ↦ (p n).extend (u n t)
  let γ := fun t ↦ ∑' n, F n t
  let c := fun t : ℝ ↦ (projIcc 0 1 zero_le_one t : ℝ)
  have hclip (n : ℕ) (t : ℝ) : (p n).extend t = (p n).extend (c t) :=
    ((p n).extend_extends' (projIcc 0 1 zero_le_one t)).symm
  have hcmem (t : ℝ) : c t ∈ Icc 0 1 := (projIcc 0 1 zero_le_one t).2
  have hcm : Monotone c := fun _ _ h ↦ monotone_projIcc zero_le_one h
  have hum (n : ℕ) : Monotone (u n) := fun a b hab ↦
    sub_le_sub_right (div_le_div_of_nonneg_right hab (hpos _).le) 1
  have hvF (n : ℕ) : eVariationOn (F n) (Icc 0 1) ≤ ENNReal.ofReal (B n) := by
    rw [eVariationOn.congr (g := (p n).extend ∘ c ∘ u n) (fun t _ ↦ hclip n (u n t))]
    exact (eVariationOn.comp_le_of_monotoneOn _ _ ((hcm.comp (hum n)).monotoneOn _)
      (fun t _ ↦ hcmem (u n t))).trans (hvar n)
  have hF (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ B n := by
    have h := (eVariationOn.edist_le (p n).extend (hcmem (u n t))
      (left_mem_Icc.mpr zero_le_one)).trans (hvar n)
    rw [← hclip, Path.extend_zero, edist_dist, dist_zero_right] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hB n)).mp h
  have hbelow (n : ℕ) {t : ℝ} (ht : t ≤ levelRadius (n+1)) : F n t = 0 := by
    apply (p n).extend_of_le_zero
    exact sub_nonpos.mpr ((div_le_iff₀ (hpos _)).mpr (by simpa using ht))
  have habove (n : ℕ) {t : ℝ} (ht : levelRadius n ≤ t) : F n t = 0 := by
    apply (p n).extend_of_one_le
    have h := (le_div_iff₀ (hpos (n+1))).mpr ((hR n).symm.trans_le ht)
    change 1 ≤ t / levelRadius (n+1) - 1
    linarith
  refine ⟨γ, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (tendstoUniformlyOn_tsum_of_cofinite_eventually (f := F) hs
      (Eventually.of_forall fun n t _ ↦ hF n t)).continuousOn
      (Frequently.of_forall fun A ↦ continuousOn_finsetSum _ fun n _ ↦ ?_)
    have hU : Continuous (u n) := by dsimp [u]; fun_prop
    exact ((p n).continuous_extend.comp hU).continuousOn
  · have hw : ∀ t ∈ Icc (0 : ℝ) 1, Summable (fun n ↦ F n t) :=
      fun t _ ↦ hs.of_norm_bounded (fun n ↦ hF n t)
    apply ne_top_of_le_ne_top _ ((variation_tsum_le hw).trans (ENNReal.tsum_le_tsum hvF))
    rw [← ENNReal.ofReal_tsum_of_nonneg hB hs]
    exact ENNReal.ofReal_ne_top
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    simp [γ, hbelow _ (hpos _).le]
  · intro n z hz
    obtain ⟨v, rfl⟩ := hz
    let t := levelRadius (n+1) * ((v : ℝ) + 1)
    have htlo : levelRadius (n+1) ≤ t := by
      dsimp [t]
      nlinarith [mul_nonneg (hpos (n+1)).le v.2.1]
    have hthi : t ≤ levelRadius n := by
      rw [hR n]
      exact (mul_le_mul_of_nonneg_left (show (v : ℝ) + 1 ≤ 2 by linarith [v.2.2])
        (hpos (n+1)).le).trans_eq (mul_comm _ _)
    have htn : levelRadius n ≤ 1 := by
      simpa [levelRadius] using hanti (Nat.zero_le n)
    refine ⟨t, ⟨(hpos _).le.trans htlo, hthi.trans htn⟩, ?_⟩
    have hothers (m : ℕ) (hm : m ≠ n) : F m t = 0 := by
      rcases lt_or_gt_of_ne hm with h | h
      · exact hbelow m (hthi.trans (hanti (by omega)))
      · exact habove m ((hanti (by omega : n+1 ≤ m)).trans htlo)
    have hu : u n t = (v : ℝ) := by
      dsimp [u, t]
      field_simp [(hpos (n+1)).ne']
      <;> ring
    change (∑' m, F m t) = p n v
    rw [tsum_eq_single n hothers]
    change (p n).extend (u n t) = p n v
    rw [hu, Path.extend_extends']

private theorem counterexample_curve :
    ∃ γ : ℝ → ℂ, IsRectifiableCurve γ ∧
      MapsTo counterexample (frontier unitDisk) (γ '' Icc 0 1) := by
  let B := fun n : ℕ ↦ 60 * ((n : ℝ)+1) * levelRadius n
  have hB (n : ℕ) : 0 ≤ B n := by dsimp [B, levelRadius]; positivity
  have hs : Summable B := by
    have h₁ : Summable (fun n : ℕ ↦ (n : ℝ) * (1/2 : ℝ)^n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by norm_num : ‖(1/2 : ℝ)‖ < 1)
    have h₂ : Summable (fun n : ℕ ↦ (1/2 : ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ((h₁.add h₂).mul_left 60).congr fun n ↦ ?_
    dsimp [B, levelRadius]
    ring
  obtain ⟨γ, hγ, hzero, hcover⟩ := pack_loops levelLoop B hB hs variation_levelLoop_le
  refine ⟨γ, hγ, fun z hz ↦ ?_⟩
  rcases counterexample_boundary_classification hz with h | ⟨n, hn⟩ | ⟨n, σ, t, hσ, ht, he⟩
  · rwa [h]
  · apply hcover n
    rw [levelLoop, Path.trans_range, Path.trans_range]
    exact Or.inl (Or.inl (pathLoop_range _ (circlePath_covers n hn)))
  · have hm (a : ℝ) : transitionArc n a t ∈ range (pathLoop (arcPath n a)) := by
      exact pathLoop_range _ ⟨⟨t, ht⟩, rfl⟩
    apply hcover n
    rw [levelLoop, Path.trans_range, Path.trans_range]
    change counterexample z = transitionArc n σ t at he
    rw [he]
    rcases abs_eq_abs.mp (hσ.trans abs_one.symm) with rfl | rfl
    · exact Or.inl (Or.inr (hm 1))
    · exact Or.inr (hm (-1))

private theorem phase_grid {p : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hp : ContinuousOn p (Icc a b)) (N : ℕ) (hN : p a + (N : ℝ)*d ≤ p b) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, u i ∈ Icc a b) ∧
      ∀ i ≤ N, p (u i) = p a + (i : ℝ)*d := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ a, monotone_const, fun _ ↦ left_mem_Icc.mpr hab,
      fun i hi ↦ by
        have he : i = 0 := by omega
        simp [he]⟩
  | succ N ih =>
    have hN' : p a + (N : ℝ)*d ≤ p b := by
      rw [Nat.cast_succ, add_mul, one_mul] at hN
      linarith
    obtain ⟨u, hum, hu, hup⟩ := ih hN'
    have huv := hu N
    have hsub : Icc (u N) b ⊆ Icc a b := Icc_subset_Icc_left huv.1
    have hval : p a + (↑(N+1) : ℝ)*d ∈ Icc (p (u N)) (p b) := by
      refine ⟨?_, hN⟩
      rw [hup N le_rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    obtain ⟨v, hv, hvp⟩ := intermediate_value_Icc huv.2 (hp.mono hsub) hval
    refine ⟨fun i ↦ if i ≤ N then u i else v, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ N
      · simpa only [if_pos hj, if_pos (hij.trans hj)] using hum hij
      · by_cases hi : i ≤ N
        · simpa only [if_pos hi, if_neg hj] using (hum hi).trans hv.1
        · simp [hi, hj]
    · intro i
      change (if i ≤ N then u i else v) ∈ Icc a b
      split_ifs
      · exact hu i
      · exact hsub hv
    · intro i hi
      change p (if i ≤ N then u i else v) = p a + (i : ℝ)*d
      split_ifs with hi'
      · exact hup i hi'
      · have he : i = N+1 := by omega
        simpa only [he] using hvp

private theorem anglePoint_add_pi (x : ℝ) : anglePoint (x + Real.pi) = -anglePoint x := by
  simp only [anglePoint, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg, mul_one]

private theorem boundary_variation_lower (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)^n) ≤
      eVariationOn (counterexample ∘ anglePoint) (Icc 0 (2 * Real.pi)) := by
  let a := 2 * threshold n
  let b := 3 * threshold n
  let p := fun x : ℝ ↦ (phase (x : ℂ)).re
  let N : ℕ := 4^n
  have hab : a ≤ b := by dsimp [a, b]; linarith [threshold_pos n]
  have hphase' : ContinuousOn phase closedUpper := by
    unfold phase
    have := stepSum_continuous
    fun_prop
  have hp : Continuous p := Complex.continuous_re.comp
    (continuousOn_univ.mp (hphase'.comp Complex.continuous_ofReal.continuousOn
      fun x _ ↦ closedUpper_real x))
  have hN0 : 0 ≤ (4 : ℝ)^n := by positivity
  have hN : p a + (N : ℝ) * Real.pi ≤ p b := by
    have hinc : threshold n / 2 ≤ p b - p a := phase_long_increment n
    have ht : threshold n = 16 * (4 : ℝ)^n := by norm_num [threshold, pow_add, mul_comm]
    rw [ht] at hinc
    have hh : (N : ℝ) = (4 : ℝ)^n := by simp [N]
    rw [hh]
    nlinarith [mul_nonneg hN0 (show 0 ≤ 4 - Real.pi by linarith [Real.pi_lt_four])]
  obtain ⟨u, hum, hu, hup⟩ := phase_grid hab Real.pi_pos.le hp.continuousOn N hN
  have hsum := eVariationOn.sum_le (f := counterexample ∘ anglePoint) (n := N)
    (realAngle_strictMono.monotone.comp hum) (s := Icc 0 (2*Real.pi))
    (fun i ↦ realAngle_mem (u i))
  let r := (1 / 2 : ℝ) ^ (n+1)
  have hdist (i : ℕ) (hi : i ∈ Finset.range N) :
      edist ((counterexample ∘ anglePoint) (realAngle (u (i+1))))
        ((counterexample ∘ anglePoint) (realAngle (u i))) =
        ENNReal.ofReal ((1 / 2 : ℝ)^n) := by
    have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
    have hphase : p (u (i+1)) = p (u i) + Real.pi := by
      rw [hup _ hi', hup _ (by omega), Nat.cast_add, Nat.cast_one]
      ring
    have hv (j : ℕ) : upperMap (u j : ℂ) = (r : ℂ) * anglePoint (p (u j)) := by
      rw [upperMap_polar, upperMap_norm_long (hu j)]
    simp only [Function.comp_apply, counterexample_realAngle, hv, hphase,
      anglePoint_add_pi, edist_dist, dist_eq_norm]
    rw [show (r : ℂ) * -anglePoint (p (u i)) - (r : ℂ) * anglePoint (p (u i)) =
      (-2 : ℂ) * (r : ℂ) * anglePoint (p (u i)) by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ r by positivity), anglePoint, Complex.norm_exp_ofReal_mul_I]
    apply congrArg ENNReal.ofReal
    norm_num [r, pow_succ]
    <;> ring
  change (∑ i ∈ Finset.range N, edist ((counterexample ∘ anglePoint) (realAngle (u (i+1))))
    ((counterexample ∘ anglePoint) (realAngle (u i)))) ≤ _ at hsum
  rw [Finset.sum_congr rfl hdist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)] at hsum
  convert hsum using 2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

private theorem counterexample_not_bv :
    ¬ BoundedVariationOn (counterexample ∘ anglePoint) (Icc 0 (2 * Real.pi)) := by
  intro hvar
  obtain ⟨n, hn⟩ := exists_nat_gt
    (eVariationOn (counterexample ∘ anglePoint) (Icc 0 (2 * Real.pi))).toReal
  have hn' : (n : ℝ) < (2 : ℝ)^n := by exact_mod_cast n.lt_two_pow_self
  have hbound := (ENNReal.ofReal_le_iff_le_toReal hvar).mp (boundary_variation_lower n)
  exact (hn.trans hn').not_ge hbound

end MO239269

open MO239269 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239269.main) := by
  obtain ⟨γ, hγ, hmap⟩ := counterexample_curve
  exact disproof_of_boundary hγ counterexample_holomorphic counterexample_continuous
    hmap rfl counterexample_not_bv
