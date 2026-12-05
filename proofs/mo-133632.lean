import OMAStatements.S_mo_133632
import Mathlib

open Complex Filter MeasureTheory Set
open scoped Topology

namespace OMA.P_mo_133632

private theorem integrable_moment {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (c * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := 1) (b := -c.re) (by norm_num) (by norm_num) (neg_pos.mpr hc)
  refine (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp ?_
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp [Real.rpow_one, Complex.norm_exp, abs_of_pos (mem_Ioi.mp hx),
    Complex.mul_re]

private theorem moment_tendsto {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (c * x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-c.re) (neg_pos.mpr hc)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [Real.rpow_one, Complex.norm_exp, abs_of_nonneg hx, Complex.mul_re]

-- Integrate by parts on the positive half-line. Both boundary terms vanish.
private theorem integral_moment {c : ℂ} (hc : c.re < 0) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (c * x)) = (c ^ 2)⁻¹ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (c * t) / c)
        (Complex.exp (c * x)) x := by
    have h := (Complex.hasDerivAt_exp (c * x)).comp
      (x : ℂ) (hasDerivAt_const_mul c)
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hc0] using
      (h.div_const c).comp_ofReal
  have he : IntegrableOn (fun x : ℝ => Complex.exp (c * x) / c) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hc 0).div_const c
  have hzero : Tendsto ((fun x : ℝ => (x : ℂ)) *
      (fun x : ℝ => Complex.exp (c * x) / c)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => (x : ℂ) * (Complex.exp (c * x) / c)) := by
      fun_prop
    have ht : ContinuousWithinAt
        (fun x : ℝ => (x : ℂ) * (Complex.exp (c * x) / c)) (Ioi 0) 0 :=
      hcont.continuousWithinAt
    simpa [ContinuousWithinAt, Pi.mul_def] using ht
  have htop : Tendsto ((fun x : ℝ => (x : ℂ)) *
      (fun x : ℝ => Complex.exp (c * x) / c)) atTop (𝓝 0) := by
    simpa [Pi.mul_def, mul_div_assoc] using (moment_tendsto hc).div_const c
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x _ => Complex.ofRealCLM.hasDerivAt (x := x))
    (fun x _ => hd x) (integrable_moment hc)
    (by simpa [Pi.mul_def] using he) hzero htop
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, sub_zero] at h
  rw [h, integral_div, integral_exp_mul_complex_Ioi hc 0]
  simp [div_eq_mul_inv, pow_two]

private noncomputable def signal (x : ℝ) : ℂ :=
  (↑(max x 0) : ℂ) * Complex.exp (-(x : ℂ))

private theorem signal_eq_indicator :
    signal = (Ioi (0 : ℝ)).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (-(x : ℂ))) := by
  funext x
  by_cases hx : 0 < x
  · simp [signal, hx, max_eq_left hx.le]
  · simp [signal, hx, max_eq_right (le_of_not_gt hx)]

private noncomputable def fourierExtension (z : ℂ) : ℂ :=
  (((-1 : ℂ) - Complex.I * z) ^ 2)⁻¹

private theorem real_part (z : ℂ) : ((-1 : ℂ) - Complex.I * z).re = z.im - 1 := by
  simp [Complex.mul_re]
  ring

private theorem denominator_ne {z : ℂ} (hz : z.im < 1) :
    (-1 : ℂ) - Complex.I * z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [real_part, Complex.zero_re] at hr
  linarith

private theorem fourierExtension_eq_fourier (ξ : ℝ) :
    fourierExtension ξ = ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * signal x := by
  have hneg : ((-1 : ℂ) - Complex.I * (ξ : ℂ)).re < 0 := by
    simp
  rw [fourierExtension, ← integral_moment hneg, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x
  · simp only [signal, max_eq_left hx.le, indicator_of_mem (mem_Ioi.mpr hx)]
    rw [show ((-1 : ℂ) - Complex.I * (ξ : ℂ)) * (x : ℂ) =
      -Complex.I * (ξ : ℂ) * (x : ℂ) + -(x : ℂ) by ring, Complex.exp_add]
    ring
  · simp [signal, hx, max_eq_right (le_of_not_gt hx)]

private theorem norm_fourierExtension (ξ η : ℝ) :
    ‖fourierExtension ((ξ : ℂ) + η * Complex.I)‖ = ((1 - η) ^ 2 + ξ ^ 2)⁻¹ := by
  rw [fourierExtension, norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
  ring

-- A single integrable majorant controls all slices in each smaller strip.
private noncomputable def majorant (b x : ℝ) : ℝ :=
  (((1 - b) ^ 2)⁻¹) * (1 + x ^ 2)⁻¹

private theorem integrable_majorant (b : ℝ) : Integrable (majorant b) :=
  integrable_inv_one_add_sq.const_mul _

private theorem slice_le_majorant (b η x : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hη : |η| ≤ b) : ‖fourierExtension ((x : ℂ) + η * Complex.I)‖ ≤ majorant b x := by
  have hδ : 0 < 1 - b := sub_pos.mpr hb₁
  have hη' : 1 - b ≤ 1 - η := sub_le_sub_left ((le_abs_self η).trans hη) _
  have hsq : (1 - b) ^ 2 ≤ (1 - η) ^ 2 := by
    gcongr
  have hs : (1 - b) ^ 2 ≤ 1 := pow_le_one₀ hδ.le (sub_le_self _ hb₀)
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg x)
  rw [norm_fourierExtension, majorant, ← mul_inv]
  apply inv_anti₀ (by positivity)
  nlinarith

private theorem integrable_slice {η : ℝ} (hη : |η| < 1) :
    Integrable (fun ξ : ℝ => fourierExtension ((ξ : ℂ) + η * Complex.I)) := by
  apply (integrable_majorant |η|).mono'
  · apply Continuous.aestronglyMeasurable
    unfold fourierExtension
    apply Continuous.inv₀ (by fun_prop)
    intro ξ
    apply pow_ne_zero
    apply denominator_ne
    have h := (le_abs_self η).trans_lt hη
    simpa [Complex.add_im, Complex.mul_im] using h
  · exact ae_of_all _ (fun x => slice_le_majorant _ _ x (abs_nonneg _) hη le_rfl)

private theorem endpoint_fails :
    ¬ (∃ C : ℝ, ∀ x : ℝ, ‖signal x‖ ≤ C * Real.exp (-(1 : ℝ) * |x|)) := by
  rintro ⟨C, hC⟩
  let x : ℝ := max C 0 + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hCx : C < x := by
    dsimp [x]
    linarith [le_max_left C 0]
  have h := hC x
  simp [signal, max_eq_left hx, abs_of_nonneg hx, Complex.norm_exp] at h
  exact (not_le_of_gt hCx) (le_of_mul_le_mul_right h (Real.exp_pos _))

end OMA.P_mo_133632

open OMA.P_mo_133632

theorem OMA.solution : type_of% @OMA.S_mo_133632.main := by
  refine ⟨1, signal, fourierExtension, zero_lt_one, ?_, ?_, fourierExtension_eq_fourier, ?_,
    fun η => integrable_slice (η := η), ?_, endpoint_fails⟩
  · unfold signal
    fun_prop
  · rw [signal_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
    simpa using integrable_moment (c := -1) (by norm_num)
  · intro z hz
    have hz' : z.im < 1 := (le_abs_self _).trans_lt hz
    unfold fourierExtension
    have h : DifferentiableAt ℂ (fun w : ℂ => (((-1 : ℂ) - Complex.I * w) ^ 2)) z := by
      fun_prop
    exact (h.inv (pow_ne_zero 2 (denominator_ne hz'))).differentiableWithinAt
  · intro b hb hb'
    refine ⟨∫ x : ℝ, majorant b x, fun η hη => ?_⟩
    exact integral_mono (integrable_slice (hη.trans hb')).norm (integrable_majorant b)
      (slice_le_majorant b η · hb.le hb' hη.le)
