import OMAStatements.S_mo_125281
import Mathlib

/-!
# Inversion on the fundamental strip

Credit: @parton69
The log-Gamma Fourier transforms, a causal exponential kernel and Fourier
inversion give a real Bessel integral for the original downward contour.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace CosinePowerAsymptotics

private noncomputable def gammaLaplaceTerm (a z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))

private noncomputable def gammaLaplace (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), gammaLaplaceTerm a z t

private theorem integrableRealGammaWeight {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(b * t))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hb

private theorem normGammaLaplaceTerm (a z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gammaLaplaceTerm a z t‖ = t ^ (a.re - 1) * Real.exp (-(z.re * t)) := by
  simp [gammaLaplaceTerm, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_exp, Complex.mul_re]

private theorem integrableGammaLaplaceTerm {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (gammaLaplaceTerm a z) (Ioi 0) := by
  apply (integrableRealGammaWeight (s := a.re - 1) (by linarith) hz).mono'
  · exact (show Measurable (gammaLaplaceTerm a z) by unfold gammaLaplaceTerm; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (normGammaLaplaceTerm a z ht).le

private theorem differentiableGammaLaplace {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (gammaLaplace a) z := by
  let F' (w : ℂ) (t : ℝ) : ℂ := -(t : ℂ) * gammaLaplaceTerm a w t
  have hmeas (w : ℂ) : Measurable (gammaLaplaceTerm a w) := by unfold gammaLaplaceTerm; fun_prop
  have hm' : Measurable (F' z) := by unfold F' gammaLaplaceTerm; fun_prop
  let b := z.re / 2
  have hb : 0 < b := div_pos hz two_pos
  have boundIntegrable : IntegrableOn (fun t : ℝ => t ^ a.re * Real.exp (-(b * t))) (Ioi 0) :=
    integrableRealGammaWeight (by linarith) hb
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := gammaLaplaceTerm a) (F' := F')
    (bound := fun t => t ^ a.re * Real.exp (-(b * t)))
    (Metric.ball_mem_nhds z hb) (Eventually.of_forall fun w => (hmeas w).aestronglyMeasurable)
    (integrableGammaLaplaceTerm ha hz) hm'.aestronglyMeasurable ?_ boundIntegrable ?_).2
  · exact h.differentiableAt
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro w hw
    have ht' : 0 < t := ht
    have hnorm : ‖w - z‖ < b := by simpa [dist_eq_norm] using hw
    have hdiff : |w.re - z.re| < b := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans_lt hnorm
    have hw' : b ≤ w.re := by dsimp [b] at hdiff ⊢; linarith [(abs_lt.mp hdiff).1]
    unfold F'
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht', normGammaLaplaceTerm _ _ ht']
    rw [← mul_assoc, mul_comm t, ← Real.rpow_add_one ht'.ne']
    have hsum : a.re - 1 + 1 = a.re := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hw' ht'.le]))
      (Real.rpow_nonneg ht'.le _)
  · exact Eventually.of_forall fun t w _ => by
      have h := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul ((t : ℂ) ^ (a - 1))
      change HasDerivAt (fun w => gammaLaplaceTerm a w t)
        ((t : ℂ) ^ (a - 1) * (Complex.exp (-w * (t : ℂ)) * (-1 * (t : ℂ)))) w at h
      change HasDerivAt (fun w => gammaLaplaceTerm a w t)
        (-(t : ℂ) * ((t : ℂ) ^ (a - 1) * Complex.exp (-w * (t : ℂ)))) w
      convert h using 1
      ring

theorem gamma_laplace_right_halfPlane {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    gammaLaplace a z = Complex.exp (-a * Complex.log z) * Complex.Gamma a := by
  let U := {w : ℂ | 0 < w.re}
  let G (w : ℂ) := Complex.exp (-a * Complex.log w) * Complex.Gamma a
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear 0
  have haF : AnalyticOnNhd ℂ (gammaLaplace a) U :=
    (show DifferentiableOn ℂ (gammaLaplace a) U from fun w hw =>
      (differentiableGammaLaplace ha hw).differentiableWithinAt).analyticOnNhd hU
  have haG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw)))
    exact ((hlog.const_mul (-a)).cexp.mul_const (Complex.Gamma a)).differentiableAt.differentiableWithinAt
  have heq (r : ℝ) (hr : 0 < r) : gammaLaplace a (r : ℂ) = G (r : ℂ) := by
    unfold gammaLaplace G
    have hh := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
    rw [show (∫ t in Ioi (0 : ℝ), gammaLaplaceTerm a (r : ℂ) t) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) by
      simp [gammaLaplaceTerm, neg_mul]]
    rw [hh]
    congr 1
    have hcast : ((1 / r : ℝ) : ℂ) = 1 / (r : ℂ) := by push_cast; rfl
    rw [Complex.cpow_def_of_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')),
      ← hcast, ← Complex.ofReal_log (one_div_pos.mpr hr).le, one_div, Real.log_inv,
      Complex.ofReal_neg, Complex.ofReal_log hr.le]
    congr 1
    ring
  have hacc : (1 : ℂ) ∈ closure ({w | gammaLaplace a w = G w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro e he
    let r : ℝ := 1 + e / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hr' : r ≠ 1 := by dsimp [r]; linarith
    refine ⟨(r : ℂ), ⟨heq r hr, ?_⟩, ?_⟩
    · simpa using hr'
    · show dist (1 : ℂ) (r : ℂ) < e
      rw [← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
        abs_of_nonpos (by dsimp [r]; linarith)]
      dsimp [r]
      linarith
  exact haF.eqOn_of_preconnected_of_mem_closure haG hconv.isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hacc hz

end CosinePowerAsymptotics

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real
open scoped FourierTransform

private noncomputable def logGammaDensity (c : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (c * (x : ℂ) - (Real.exp x : ℂ))

private theorem exp_image_univ : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact Real.exp_pos x
  · intro hy
    exact ⟨Real.log y, mem_univ _, Real.exp_log hy⟩

private theorem integral_full_exp_substitution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x, Real.exp x • f (Real.exp x)) = ∫ y in Ioi (0 : ℝ), f y := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := Real.exp) (f' := Real.exp) (s := univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn univ) f
  simpa only [exp_image_univ, Measure.restrict_univ] using h.symm

private theorem integrable_full_exp_substitution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable (fun x => Real.exp x • f (Real.exp x)) ↔ IntegrableOn f (Ioi (0 : ℝ)) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := Real.exp) (f' := Real.exp) (s := univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn univ) f
  simpa only [exp_image_univ, integrableOn_univ] using h.symm

private theorem logGamma_pointwise (c : ℂ) (x : ℝ) :
    Real.exp x • ((Real.exp (-Real.exp x) : ℂ) * (Real.exp x : ℂ) ^ (c - 1)) = logGammaDensity c x := by
  unfold logGammaDensity
  rw [Complex.real_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem logGamma_integrable {c : ℂ} (hc : 0 < c.re) : Integrable (logGammaDensity c) := by
  have h := (integrable_full_exp_substitution (fun x : ℝ =>
    (Real.exp (-x) : ℂ) * (x : ℂ) ^ (c - 1))).2 (Complex.GammaIntegral_convergent hc)
  simpa only [logGamma_pointwise] using h

private theorem logGamma_integral {c : ℂ} (hc : 0 < c.re) :
    (∫ x, logGammaDensity c x) = Complex.Gamma c := by
  rw [Complex.Gamma_eq_integral hc, Complex.GammaIntegral, ← integral_full_exp_substitution]
  simp only [logGamma_pointwise]

private theorem fourier_logGamma {c : ℂ} (hc : 0 < c.re) (u : ℝ) :
    𝓕 (logGammaDensity c) u = Complex.Gamma (c - frequency u) := by
  have hc' : 0 < (c - frequency u).re := by simpa [frequency, Complex.mul_re] using hc
  rw [← logGamma_integral hc', Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [logGammaDensity, frequency, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem norm_Gamma_vertical (c u : ℝ) (hc : 0 < c) :
    ‖Complex.Gamma ((c : ℂ) - frequency u)‖ ≤ Real.Gamma c := by
  have hreal : 0 < ((c : ℂ) - frequency u).re := by simpa [frequency, Complex.mul_re] using hc
  rw [Complex.Gamma_eq_integral hreal, Complex.GammaIntegral, Real.Gamma_eq_integral hc]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  change ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ ((c : ℂ) - frequency u - 1)‖ =
    Real.exp (-x) * x ^ (c - 1)
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp [frequency, Complex.mul_re]

end GammaContour

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real
open scoped FourierTransform

private noncomputable def ramp (r x : ℝ) : ℂ :=
  (max x 0 : ℝ) * Complex.exp (-(r : ℂ) * (max x 0 : ℝ))

private theorem ramp_eq_indicator (r : ℝ) :
    ramp r = (Ioi (0 : ℝ)).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ))) := by
  funext x
  by_cases hx : 0 < x
  · simp [ramp, show x ∈ Ioi (0 : ℝ) from hx, max_eq_left hx.le]
  · simp [ramp, show x ∉ Ioi (0 : ℝ) from hx, max_eq_right (le_of_not_gt hx)]

private theorem ramp_cont (r : ℝ) : Continuous (ramp r) := by unfold ramp; fun_prop

private theorem ramp_bounded (r : ℝ) (hr : 0 < r) : BddAbove (range fun x => ‖ramp r x‖) := by
  refine ⟨r⁻¹, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have h : r * max x 0 ≤ Real.exp (r * max x 0) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  change ‖((max x 0 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * (max x 0 : ℝ))‖ ≤ r⁻¹
  rw [norm_mul, Complex.norm_of_nonneg hx, Complex.norm_exp]
  have he : (-(r : ℂ) * (max x 0 : ℝ)).re = -(r * max x 0) := by simp [Complex.mul_re, neg_mul]
  rw [he, Real.exp_neg, ← div_eq_mul_inv, ← one_div r]
  exact (div_le_div_iff₀ (Real.exp_pos _) hr).mpr (by simpa only [one_mul, mul_comm] using h)

private theorem ramp_integrable (r : ℝ) (hr : 0 < r) : Integrable (ramp r) := by
  rw [ramp_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  have h := CosinePowerAsymptotics.integrableGammaLaplaceTerm
    (a := 2) (z := (r : ℂ)) (by norm_num) (by simpa using hr)
  have hEq : CosinePowerAsymptotics.gammaLaplaceTerm 2 (r : ℂ) =
      fun x : ℝ => (x : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) := by
    funext x
    unfold CosinePowerAsymptotics.gammaLaplaceTerm
    rw [show (2 - 1 : ℂ) = 1 by norm_num, Complex.cpow_one]
  exact hEq ▸ h

private theorem integral_complex_ramp {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) * Complex.exp (-z * (x : ℂ))) = 1 / z ^ 2 := by
  have h := CosinePowerAsymptotics.gamma_laplace_right_halfPlane (a := 2) (by norm_num) hz
  have hz0 : z ≠ 0 := by intro hf; simp [hf] at hz
  have hΓ : Complex.Gamma 2 = 1 := by
    simpa using (Complex.Gamma_nat_eq_factorial 1)
  have he : Complex.exp (-(2 : ℂ) * Complex.log z) = 1 / z ^ 2 := by
    rw [neg_mul, Complex.exp_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hz0, one_div]
  rw [hΓ, mul_one, he] at h
  simpa only [CosinePowerAsymptotics.gammaLaplace, CosinePowerAsymptotics.gammaLaplaceTerm,
    show (2 - 1 : ℂ) = 1 by norm_num, Complex.cpow_one] using h

private theorem fourier_ramp (r : ℝ) (hr : 0 < r) (u : ℝ) :
    𝓕 (ramp r) u = 1 / ((r : ℂ) + frequency u) ^ 2 := by
  have hr' : 0 < ((r : ℂ) + frequency u).re := by simpa [frequency, Complex.mul_re] using hr
  rw [← integral_complex_ramp hr', Real.fourier_real_eq_integral_exp_smul, ramp_eq_indicator,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : 0 < x
    · have hxm : x ∈ Ioi (0 : ℝ) := hx
      simp only [indicator_of_mem hxm, smul_eq_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      unfold frequency
      push_cast
      ring
    · have hxm : x ∉ Ioi (0 : ℝ) := hx
      simp [hxm]

private theorem norm_ramp_spectrum (r u : ℝ) :
    ‖(1 : ℂ) / ((r : ℂ) + frequency u) ^ 2‖ = (r ^ 2 + (2 * Real.pi * u) ^ 2)⁻¹ := by
  rw [norm_div, norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply, one_div]
  congr 1
  simp [frequency, Complex.mul_re, Complex.mul_im, pow_two]

private theorem integrable_ramp_majorant (r : ℝ) (hr : 0 < r) :
    Integrable fun u : ℝ => (r ^ 2 + (2 * Real.pi * u) ^ 2)⁻¹ := by
  let c := min (r ^ 2) ((2 * Real.pi) ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine (_root_.integrable_inv_one_add_sq.const_mul c⁻¹).mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun u => by
    change ‖(r ^ 2 + (2 * Real.pi * u) ^ 2)⁻¹‖ ≤ c⁻¹ * (1 + u ^ 2)⁻¹
    have H : 0 < r ^ 2 + (2 * Real.pi * u) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr H.le), ← mul_inv]
    apply inv_anti₀ (by positivity)
    have h₁ : c ≤ r ^ 2 := min_le_left _ _
    have h₂ : c ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]

end GammaContour

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real
open scoped FourierTransform Convolution

private noncomputable def gammaPair (c d : ℝ) : ℝ → ℂ :=
  logGammaDensity (c : ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] logGammaDensity (d : ℂ)

private noncomputable def gammaRamp (c d r : ℝ) : ℝ → ℂ :=
  gammaPair c d ⋆[ContinuousLinearMap.mul ℂ ℂ] ramp r

private noncomputable def spectrum (c d r u : ℝ) : ℂ :=
  Complex.Gamma ((c : ℂ) - frequency u) * Complex.Gamma ((d : ℂ) - frequency u) *
    (1 / ((r : ℂ) + frequency u) ^ 2)

private theorem gammaPair_integrable {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : Integrable (gammaPair c d) := by
  exact (logGamma_integrable (c := (c : ℂ)) (by simpa using hc)).integrable_convolution _
    (logGamma_integrable (c := (d : ℂ)) (by simpa using hd))

private theorem gammaRamp_integrable {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    Integrable (gammaRamp c d r) :=
  (gammaPair_integrable hc hd).integrable_convolution _ (ramp_integrable r hr)

private theorem gammaRamp_continuous {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    Continuous (gammaRamp c d r) :=
  (ramp_bounded r hr).continuous_convolution_right_of_integrable _ (gammaPair_integrable hc hd) (ramp_cont r)

private theorem fourier_gammaRamp {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (u : ℝ) :
    𝓕 (gammaRamp c d r) u = spectrum c d r u := by
  have hci : Integrable (logGammaDensity (c : ℂ)) := logGamma_integrable (by simpa using hc)
  have hdi : Integrable (logGammaDensity (d : ℂ)) := logGamma_integrable (by simpa using hd)
  unfold gammaRamp
  rw [Real.fourier_mul_convolution_eq (gammaPair_integrable hc hd) (ramp_integrable r hr),
    gammaPair, Real.fourier_mul_convolution_eq hci hdi, fourier_logGamma (by simpa using hc),
    fourier_logGamma (by simpa using hd), fourier_ramp r hr]
  rfl

private theorem gamma_vertical_continuous (c : ℝ) (hc : 0 < c) :
    Continuous (fun u : ℝ => Complex.Gamma ((c : ℂ) - frequency u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have H : Continuous (fun u : ℝ => (c : ℂ) - frequency u) := by unfold frequency; fun_prop
  refine (Complex.continuousAt_Gamma _ ?_).comp H.continuousAt
  intro n hn
  have hn' := congr_arg Complex.re hn
  have hc' : c = -(n : ℝ) := by simpa [frequency, Complex.mul_re] using hn'
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem spectrum_integrable {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    Integrable (spectrum c d r) := by
  have H : Continuous (fun u : ℝ => (1 : ℂ) / ((r : ℂ) + frequency u) ^ 2) := by
    apply continuous_const.div (show Continuous (fun u : ℝ => ((r : ℂ) + frequency u) ^ 2) from
      (by unfold frequency; fun_prop))
    intro u
    apply pow_ne_zero
    intro hu
    have := congr_arg Complex.re hu
    simp [frequency, Complex.mul_re, hr.ne'] at this
  have hm : Continuous (spectrum c d r) :=
    ((gamma_vertical_continuous c hc).mul (gamma_vertical_continuous d hd)).mul H
  refine ((integrable_ramp_majorant r hr).const_mul (Real.Gamma c * Real.Gamma d)).mono'
    hm.measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by
    unfold spectrum
    rw [norm_mul, norm_mul, norm_ramp_spectrum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_Gamma_vertical c u hc) (norm_Gamma_vertical d u hd) (norm_nonneg _)
        (Real.Gamma_pos_of_pos hc).le) (inv_nonneg.mpr (by positivity))

private theorem gammaRamp_integral {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (x : ℝ) :
    ∫ u, Complex.exp (frequency u * (x : ℂ)) * spectrum c d r u = gammaRamp c d r x := by
  have hspec : 𝓕 (gammaRamp c d r) = spectrum c d r := funext (fourier_gammaRamp hc hd hr)
  have hi : Integrable (𝓕 (gammaRamp c d r)) := hspec.symm ▸ spectrum_integrable hc hd hr
  have hinv := congr_fun
    ((gammaRamp_continuous hc hd hr).fourierInv_fourier_eq (gammaRamp_integrable hc hd hr) hi) x
  rw [hspec, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  rw [← hinv]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    simp only [smul_eq_mul, frequency]
    congr 2
    push_cast
    ring

end GammaContour

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real
open scoped FourierTransform Convolution

private theorem gammaPair_bessel (l a x : ℝ) :
    gammaPair l (l - a) x = (Real.exp ((l - a) * x) * besselKernel a (Real.exp x) : ℝ) := by
  have he (t : ℝ) : logGammaDensity (l : ℂ) t * logGammaDensity ((l - a : ℝ) : ℂ) (x - t) =
      (Real.exp ((l - a) * x) : ℂ) *
        (Real.exp t • (besselWeight a (Real.exp x) (Real.exp t) : ℂ)) := by
    have hpow : (Real.exp t) ^ (a - 1) = Real.exp (t * (a - 1)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have h_exp : Real.exp x / Real.exp t = Real.exp (x - t) := (Real.exp_sub x t).symm
    unfold logGammaDensity besselWeight
    rw [hpow, h_exp, Complex.real_smul]
    simp only [Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_mul]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [gammaPair, convolution_mul]
  simp_rw [he]
  rw [integral_const_mul,
    integral_full_exp_substitution (fun y : ℝ => (besselWeight a (Real.exp x) y : ℂ)),
    integral_complex_ofReal, besselKernel, Complex.ofReal_mul]

private theorem exp_substitution_below {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (x : ℝ) :
    (∫ t in Iio x, Real.exp t • f (Real.exp t)) = ∫ y in Ioo 0 (Real.exp x), f y := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := Real.exp) (f' := Real.exp) (s := Iio x) measurableSet_Iio
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn (Iio x)) f
  simpa only [Real.image_exp_Iio] using h.symm

private theorem gammaRamp_bessel (l a x : ℝ) :
    gammaRamp l (l - a) (a + 1 - l) x =
      (Real.exp (-(a + 1 - l) * x) *
        ∫ u in Ioo (0 : ℝ) (Real.exp x), (x - Real.log u) * besselKernel a u : ℝ) := by
  let r := a + 1 - l
  let C := (Real.exp (-r * x) : ℂ)
  let F := fun u : ℝ => (((x - Real.log u) * besselKernel a u : ℝ) : ℂ)
  rw [gammaRamp, convolution_mul]
  have heq : (fun t => gammaPair l (l - a) t * ramp r (x - t)) =
      (Iio x).indicator (fun t => C * (Real.exp t • F (Real.exp t))) := by
    funext t
    by_cases ht : t < x
    · have hxt : 0 < x - t := sub_pos.mpr ht
      rw [indicator_of_mem (show t ∈ Iio x from ht), gammaPair_bessel]
      unfold ramp F C
      rw [max_eq_left hxt.le, Real.log_exp, Complex.real_smul]
      push_cast
      have h_exp : Complex.exp (((l - a : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(r : ℂ) * ((x : ℂ) - (t : ℂ))) =
          Complex.exp (-(r : ℂ) * (x : ℂ)) * Complex.exp (t : ℂ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp [r]
        push_cast
        ring
      calc
        _ = (Complex.exp (((l - a : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(r : ℂ) * ((x : ℂ) - (t : ℂ)))) *
            (((x : ℂ) - (t : ℂ)) * (besselKernel a (Real.exp t) : ℂ)) := by
          push_cast
          ring
        _ = _ := by
          rw [h_exp]
          ring
    · have hxt : x - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
      simp [ramp, max_eq_right hxt, show t ∉ Iio x from ht]
  rw [heq, integral_indicator measurableSet_Iio, integral_const_mul, exp_substitution_below,
    integral_complex_ofReal, Complex.ofReal_mul]

end GammaContour

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real

private theorem contour_spectrum {a b l : ℝ} (hb : 0 < b) (hl : l < a + 1) (u : ℝ) :
    contourIntegrand a b l u = ((b ^ (-l) : ℝ) : ℂ) *
      (Complex.exp (frequency u * ((Real.log b : ℝ) : ℂ)) * spectrum l (l - a) (a + 1 - l) u) := by
  let s := contourLine l u
  let A := (a : ℂ) + 1 - s
  have hA : 0 < A.re := by
    have hl' : 0 < a + 1 - l := sub_pos.mpr hl
    simpa [A, s, contourLine, frequency, Complex.mul_re] using hl'
  have hAN : A ≠ 0 := by intro h; simp [h] at hA
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hA
  have hadd : (a : ℂ) + 2 - s = A + 1 := by dsimp [A]; ring
  have hSA : s - (a : ℂ) = ((l - a : ℝ) : ℂ) - frequency u := by
    dsimp [s, contourLine]
    push_cast
    ring
  have hR : A = ((a + 1 - l : ℝ) : ℂ) + frequency u := by
    dsimp [A, s, contourLine]
    push_cast
    ring
  have hpow : (b : ℂ) ^ (-s) = ((b ^ (-l) : ℝ) : ℂ) *
      Complex.exp (frequency u * ((Real.log b : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ← Complex.ofReal_log hb.le,
      Real.rpow_def_of_pos hb, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [s, contourLine]
    push_cast
    ring
  unfold contourIntegrand spectrum
  change (b : ℂ) ^ (-s) * Complex.Gamma A * Complex.Gamma s * Complex.Gamma (s - (a : ℂ)) /
      (A * Complex.Gamma ((a : ℂ) + 2 - s)) = _
  rw [hadd, Complex.Gamma_add_one A hAN, hpow, hSA, ← hR]
  change _ = _ * (_ * (Complex.Gamma s * _ * (1 / A ^ 2)))
  field_simp [hAN, hΓ]

private theorem integrate_contour {a b l : ℝ} (hb : 0 < b) (hal : a < l) (hl : l < a + 1)
    (hl₀ : 0 < l) :
    Integrable (contourIntegrand a b l) ∧
      -(∫ u, contourIntegrand a b l u) = -(besselValue a b : ℂ) := by
  have hd : 0 < l - a := sub_pos.mpr hal
  have hr : 0 < a + 1 - l := sub_pos.mpr hl
  let F := fun u => Complex.exp (frequency u * ((Real.log b : ℝ) : ℂ))
  have hF : Continuous F := by dsimp [F, frequency]; fun_prop
  have hFn (u : ℝ) : ‖F u‖ = 1 := by
    dsimp [F]
    simp [Complex.norm_exp, frequency, Complex.mul_re]
  have hsI := spectrum_integrable hl₀ hd hr
  have hI : Integrable (fun u => F u * spectrum l (l - a) (a + 1 - l) u) :=
    hsI.bdd_mul hF.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun u => (hFn u).le)
  have hEq : contourIntegrand a b l = fun u => ((b ^ (-l) : ℝ) : ℂ) *
      (F u * spectrum l (l - a) (a + 1 - l) u) := funext (contour_spectrum hb hl)
  refine ⟨hEq.symm ▸ hI.const_mul _, ?_⟩
  rw [hEq, integral_const_mul, gammaRamp_integral hl₀ hd hr, gammaRamp_bessel, Real.exp_log hb]
  push_cast
  unfold besselValue
  congr 1
  have ht : (∫ u in Ioo (0 : ℝ) b, (Real.log b - Real.log u) * besselKernel a u) =
      ∫ u in Ioo (0 : ℝ) b, Real.log (b / u) * besselKernel a u := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change (Real.log b - Real.log u) * besselKernel a u = Real.log (b / u) * besselKernel a u
    rw [Real.log_div hb.ne' (show 0 < u from hu.1).ne']
  rw [ht, Complex.ofReal_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hb, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

end GammaContour

namespace GammaContour

open OMA.S_mo_125281

open MeasureTheory Set Real Filter
open scoped Topology

private theorem parameter_continuity {a₀ b : ℝ} (ha₀ : 0 < a₀) (hb : 0 < b) :
    ContinuousAt (fun a => besselValue a b) a₀ := by
  let l := a₀ + 1 / 2
  have hl : 0 < l := by dsimp [l]; linarith
  have hnear : ∀ᶠ a : ℝ in 𝓝 a₀,
      l - a ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (1 / 4 : ℝ) ≤ a + 1 - l := by
    filter_upwards [Metric.ball_mem_nhds a₀ (by norm_num : (0 : ℝ) < 1 / 4)] with a ha
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha
    dsimp [l]
    exact ⟨⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩, by linarith [ha.1, ha.2]⟩
  have hcomp : IsCompact (Real.Gamma '' Icc (1 / 4 : ℝ) (3 / 4)) := by
    apply isCompact_Icc.image_of_continuousOn
    apply Real.differentiableOn_Gamma_Ioi.continuousOn.mono
    exact fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨G, hG⟩ := hcomp.bddAbove
  let D := fun u => Complex.exp (frequency u * ((Real.log b : ℝ) : ℂ))
  let F := fun a u => D u * spectrum l (l - a) (a + 1 - l) u
  have hD : Continuous D := by dsimp [D, frequency]; fun_prop
  have hDn (u : ℝ) : ‖D u‖ = 1 := by simp [D, Complex.norm_exp, frequency, Complex.mul_re]
  have hF (a : ℝ) (hd : a < l) (hr : l < a + 1) : Integrable (F a) :=
    (spectrum_integrable hl (sub_pos.mpr hd) (sub_pos.mpr hr)).bdd_mul
      hD.measurable.aestronglyMeasurable (Eventually.of_forall fun u => (hDn u).le)
  have hcont : ContinuousAt (fun a => ∫ u, F a u) a₀ := by
    refine continuousAt_of_dominated (bound := fun u => Real.Gamma l * G *
      (((1 / 4 : ℝ) ^ 2) + (2 * Real.pi * u) ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · filter_upwards [hnear] with a ha
      exact (hF a (by linarith [ha.1.1]) (by linarith [ha.2])).aestronglyMeasurable
    · filter_upwards [hnear] with a ha
      have hd : 0 < l - a := lt_of_lt_of_le (by norm_num) ha.1.1
      have hr : 0 < a + 1 - l := lt_of_lt_of_le (by norm_num) ha.2
      have hGd : Real.Gamma (l - a) ≤ G := hG ⟨l - a, ha.1, rfl⟩
      have hGn : 0 ≤ G := (Real.Gamma_pos_of_pos hd).le.trans hGd
      exact Eventually.of_forall fun u => by
        unfold F spectrum
        rw [norm_mul, hDn, one_mul, norm_mul, norm_mul, norm_ramp_spectrum]
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) ha.2 2
        have hden : (((a + 1 - l) ^ 2) + (2 * Real.pi * u) ^ 2)⁻¹ ≤
            (((1 / 4 : ℝ) ^ 2) + (2 * Real.pi * u) ^ 2)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact add_le_add_left hsq _
        exact mul_le_mul
          (mul_le_mul (norm_Gamma_vertical l u hl) ((norm_Gamma_vertical (l - a) u hd).trans hGd)
            (norm_nonneg _) (Real.Gamma_pos_of_pos hl).le)
          hden (inv_nonneg.mpr (by positivity)) (mul_nonneg (Real.Gamma_pos_of_pos hl).le hGn)
    · exact (integrable_ramp_majorant (1 / 4) (by norm_num)).const_mul _
    · exact Eventually.of_forall fun u => by
        have hg (z : ℂ) (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
          apply Complex.continuousAt_Gamma
          intro n hn
          have he := congr_arg Complex.re hn
          simp only [Complex.neg_re, Complex.natCast_re] at he
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hg₀ : ContinuousAt (fun a : ℝ => Complex.Gamma (((l - a : ℝ) : ℂ) - frequency u)) a₀ := by
          have hf : Continuous (fun a : ℝ => ((l - a : ℝ) : ℂ) - frequency u) := by fun_prop
          apply (hg _ ?_).comp hf.continuousAt
          simp [l, frequency, Complex.mul_re]
        have hR₀ : ((a₀ + 1 - l : ℝ) : ℂ) + frequency u ≠ 0 := by
          intro h
          have he := congr_arg Complex.re h
          simp [l, frequency, Complex.mul_re] at he
          linarith
        have hden : Continuous (fun a : ℝ => (((a + 1 - l : ℝ) : ℂ) + frequency u) ^ 2) := by fun_prop
        unfold F spectrum
        exact continuousAt_const.mul ((continuousAt_const.mul hg₀).mul
          (continuousAt_const.div hden.continuousAt (pow_ne_zero _ hR₀)))
  have hres : ContinuousAt (fun a => (((b ^ (-l) : ℝ) : ℂ) * ∫ u, F a u).re) a₀ :=
    Complex.continuous_re.continuousAt.comp (hcont.const_mul _)
  apply hres.congr
  filter_upwards [hnear] with a ha
  have hdl : a < l := by linarith [ha.1.1]
  have hrl : l < a + 1 := by linarith [ha.2]
  have h := (integrate_contour hb hdl hrl hl).2
  have heq : contourIntegrand a b l = fun u => ((b ^ (-l) : ℝ) : ℂ) * F a u :=
    funext (contour_spectrum hb hrl)
  rw [heq, integral_const_mul, neg_inj] at h
  simpa only [Complex.ofReal_re] using congr_arg Complex.re h

end GammaContour

open MeasureTheory
open OMA.S_mo_125281

theorem OMA.solution : type_of% @OMA.S_mo_125281.main := by
  intro i b hi hb
  constructor
  · intro l hl₁ hl₂
    exact GammaContour.integrate_contour hb hl₁ (by linarith) (by linarith)
  · have hcont : ContinuousAt (fun a : ℝ => besselValue a b) (1 + i) :=
      GammaContour.parameter_continuity (by linarith) hb
    have H : Continuous (fun j : ℝ => 1 + j) := by fun_prop
    exact hcont.comp H.continuousAt
