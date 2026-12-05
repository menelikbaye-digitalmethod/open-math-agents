import OMAStatements.S_mo_229107
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# mo-229107

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace PositiveMomentCurve

open Complex Filter MeasureTheory Metric Real Set
open scoped Topology

/-- The polynomial that maps the unit disk to the domain in the counterexample. -/
def curve (a : ℝ) (z : ℂ) : ℂ := z + (a : ℂ) * z ^ 2

theorem differentiable_curve (a : ℝ) : Differentiable ℂ (curve a) := by
  unfold curve
  fun_prop

theorem hasDerivAt_curve (a : ℝ) (z : ℂ) :
    HasDerivAt (curve a) (1 + (a : ℂ) * (2 * z)) z := by
  have hz : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id' z
  have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa using hz.fun_pow 2
  have hm : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ 2) ((a : ℂ) * (2 * z)) z :=
    hp.const_smul (a : ℂ)
  exact hz.fun_add hm

/-- Positive powers of the parametrization have zero average over the unit circle. -/
theorem positive_moment_zero (a : ℝ) (n : ℕ) (hn : 0 < n) :
    circleAverage (fun z ↦ curve a z ^ n) 0 1 = 0 := by
  have hd : Differentiable ℂ (fun z ↦ curve a z ^ n) :=
    (differentiable_curve a).pow n
  have hc : DiffContOnCl ℂ (fun z ↦ curve a z ^ n) (ball 0 |(1 : ℝ)|) :=
    ⟨hd.differentiableOn, hd.continuous.continuousOn⟩
  rw [hc.circleAverage]
  simp [curve, hn.ne']

/-- Small nonzero perturbations are injective even on the closed disk. -/
theorem injOn_closedBall (a : ℝ) (ha : |a| < 1 / 2) :
    InjOn (curve a) (closedBall 0 1) := by
  intro z hz w hw heq
  have hzn : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hwn : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hsum : ‖z + w‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hsmall : ‖(a : ℂ) * (z + w)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |a| * ‖z + w‖ ≤ |a| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ < 1 := by linarith
  have hzprod : (z - w) * (1 + (a : ℂ) * (z + w)) = 0 := by
    calc
      _ = curve a z - curve a w := by unfold curve; ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hzprod with h | h
  · exact sub_eq_zero.mp h
  · have h' : (a : ℂ) * (z + w) = -1 := by
      linear_combination h
    simp [h'] at hsmall

/-- The curve passes through four points that cannot lie on one circle. -/
theorem not_circle (a : ℝ) (ha : a ≠ 0) (c : ℂ) (r : ℝ) :
    ∃ z ∈ sphere (0 : ℂ) 1, ‖curve a z - c‖ ≠ r := by
  by_contra! h
  have hsq (z : ℂ) (hz : ‖z‖ = 1) : Complex.normSq (curve a z - c) = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, h z (by simpa [mem_sphere, dist_eq_norm] using hz)]
  have hpos : (1 + a - c.re) ^ 2 + c.im ^ 2 = r ^ 2 := by
    have he := hsq 1 (by simp)
    simpa [curve, Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] using he
  have hneg : (-1 + a - c.re) ^ 2 + c.im ^ 2 = r ^ 2 := by
    have hval : curve a (-1) = -1 + (a : ℂ) := by simp [curve]
    have he := hsq (-1) (by simp)
    rw [hval] at he
    simpa [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] using he
  have himPos : (-a - c.re) ^ 2 + (1 - c.im) ^ 2 = r ^ 2 := by
    have hval : curve a I = -(a : ℂ) + I := by
      rw [curve, Complex.I_sq]
      ring
    have he := hsq I (by simp)
    rw [hval] at he
    simpa [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] using he
  have himNeg : (-a - c.re) ^ 2 + (-1 - c.im) ^ 2 = r ^ 2 := by
    have hval : curve a (-I) = -(a : ℂ) + -I := by
      rw [curve, neg_sq, Complex.I_sq]
      ring
    have he := hsq (-I) (by simp)
    rw [hval] at he
    simpa [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] using he
  have hcre : c.re = a := by nlinarith [hpos, hneg]
  have hcim : c.im = 0 := by nlinarith [himPos, himNeg]
  rw [hcre, hcim] at hpos himPos
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  nlinarith

private theorem continuous_parameterization (a : ℝ) :
    Continuous (fun t ↦ curve a (circleMap 0 1 t)) :=
  (differentiable_curve a).continuous.comp (continuous_circleMap 0 1)

/-- The pushforward of the normalized parameter measure. -/
noncomputable def boundaryMeasure (a : ℝ) : Measure ℂ :=
  Measure.map (fun t ↦ curve a (circleMap 0 1 t))
    (ENNReal.ofReal ((2 * π)⁻¹) • volume.restrict (Ioc 0 (2 * π)))

theorem boundaryMeasure_univ (a : ℝ) : boundaryMeasure a univ = 1 := by
  have hp : 0 < 2 * π := by positivity
  rw [boundaryMeasure, Measure.map_apply (continuous_parameterization a).measurable
    MeasurableSet.univ, preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]
  change ENNReal.ofReal ((2 * π)⁻¹) * ENNReal.ofReal (2 * π) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

theorem boundaryMeasure_positive_moment (a : ℝ) (n : ℕ) (hn : 0 < n) :
    (∫ z, z ^ n ∂boundaryMeasure a) = 0 := by
  have hp : 0 ≤ 2 * π := by positivity
  have hf : Continuous (fun z : ℂ ↦ z ^ n) := continuous_id.pow n
  rw [boundaryMeasure, integral_map_of_stronglyMeasurable
    (continuous_parameterization a).measurable hf.stronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp)]
  rw [← intervalIntegral.integral_of_le hp]
  simpa only [Real.circleAverage_def] using positive_moment_zero a n hn

/-- The arclength measure of a regular injective parametrization of the circle. -/
noncomputable def curveArcLength (f : ℂ → ℂ) : Measure ℂ :=
  let g := fun t ↦ f (circleMap 0 1 t)
  Measure.map g ((volume.restrict (Ioc 0 (2 * π))).withDensity
    (fun t ↦ ENNReal.ofReal ‖deriv g t‖))

private theorem withDensity_map_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (p : α → β) (w : β → ENNReal) (hp : Measurable p) (hw : Measurable w) :
    (μ.map p).withDensity w = (μ.withDensity (w ∘ p)).map p := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_map hp hs, lintegral_map hw hp,
    Measure.map_apply hp hs, withDensity_apply _ (hp hs)]
  rfl

private noncomputable def speed (a : ℝ) (t : ℝ) : ℝ :=
  ‖(1 : ℂ) + (a : ℂ) * (2 * circleMap 0 1 t)‖

private theorem speed_eq_deriv_norm (a : ℝ) (t : ℝ) :
    ‖deriv (fun θ ↦ curve a (circleMap 0 1 θ)) t‖ = speed a t := by
  have hd := (hasDerivAt_curve a (circleMap 0 1 t)).scomp t (hasDerivAt_circleMap 0 1 t)
  change ‖deriv (curve a ∘ circleMap 0 1) t‖ = speed a t
  rw [hd.deriv]
  simp [speed, smul_eq_mul, norm_circleMap_zero]

/-- A continuous extension of reciprocal normalized speed off the boundary. -/
noncomputable def density (a : ℝ) (z : ℂ) : ℝ :=
  ((2 * π) * max (1/2) (Real.sqrt ‖(1 : ℂ) + 4 * (a : ℂ) * z‖))⁻¹

theorem continuous_density (a : ℝ) : Continuous (density a) := by
  unfold density
  apply Continuous.inv₀
  · fun_prop
  · intro z
    exact mul_ne_zero Real.two_pi_pos.ne'
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'

private theorem speed_ge_half (t : ℝ) : 1 / 2 ≤ speed (1/10) t := by
  let b : ℂ := ((1/10 : ℝ) : ℂ) * (2 * circleMap 0 1 t)
  have hb : ‖b‖ = 1 / 5 := by
    simp [b, norm_circleMap_zero]
    norm_num
  have ht : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + b‖ + ‖b‖ := by
    simpa using norm_sub_le ((1 : ℂ) + b) b
  rw [norm_one, hb] at ht
  change 1 / 2 ≤ ‖(1 : ℂ) + b‖
  linarith

private theorem speed_mul_density (t : ℝ) :
    speed (1/10) t * density (1/10) (curve (1/10) (circleMap 0 1 t)) = (2 * π)⁻¹ := by
  have hs : Real.sqrt ‖(1 : ℂ) + 4 * ((1/10 : ℝ) : ℂ) *
      curve (1/10) (circleMap 0 1 t)‖ = speed (1/10) t := by
    have he : (1 : ℂ) + 4 * ((1/10 : ℝ) : ℂ) * curve (1/10) (circleMap 0 1 t) =
      ((1 : ℂ) + ((1/10 : ℝ) : ℂ) * (2 * circleMap 0 1 t)) ^ 2 := by
      unfold curve
      ring
    rw [he, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hp : 0 < speed (1/10) t := lt_of_lt_of_le (by norm_num) (speed_ge_half t)
  unfold density
  rw [hs, max_eq_right (speed_ge_half t), mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul]

theorem boundaryMeasure_eq_arcLength_withDensity :
    boundaryMeasure (1/10) = (curveArcLength (curve (1/10))).withDensity
      (fun z ↦ ENNReal.ofReal (density (1/10) z)) := by
  let f := fun t ↦ curve (1/10) (circleMap 0 1 t)
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  let v := fun t ↦ ENNReal.ofReal (speed (1/10) t)
  let r := fun z ↦ ENNReal.ofReal (density (1/10) z)
  have hvm : Measurable v := ENNReal.measurable_ofReal.comp (by unfold speed; fun_prop)
  have hrm : Measurable r := ENNReal.measurable_ofReal.comp (continuous_density _).measurable
  have hfm : Measurable f := (continuous_parameterization _).measurable
  have hprod : v * (r ∘ f) = fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹) := by
    funext t
    change ENNReal.ofReal (speed (1/10) t) *
      ENNReal.ofReal (density (1/10) (curve (1/10) (circleMap 0 1 t))) = _
    rw [← ENNReal.ofReal_mul (by exact norm_nonneg _), speed_mul_density]
  unfold curveArcLength
  simp_rw [speed_eq_deriv_norm]
  change boundaryMeasure (1/10) = ((μ₀.withDensity v).map f).withDensity r
  rw [withDensity_map_comp _ _ _ hfm hrm, ← withDensity_mul μ₀ hvm (hrm.comp hfm),
    hprod, withDensity_const]
  rfl

end PositiveMomentCurve

open Complex Metric Real Set PositiveMomentCurve

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229107.main) := by
  intro h
  let a : ℝ := 1 / 10
  have hsmooth : ContDiff ℝ ⊤ (curve a) := by
    unfold curve
    fun_prop
  have hinj : InjOn (curve a) (sphere (0 : ℂ) 1) :=
    (injOn_closedBall a (by norm_num [a])).mono sphere_subset_closedBall
  have hregular (t : ℝ) : deriv (fun θ ↦ curve a (circleMap 0 1 θ)) t ≠ 0 := by
    intro he
    have hn := PositiveMomentCurve.speed_eq_deriv_norm a t
    rw [he, norm_zero] at hn
    change 0 = PositiveMomentCurve.speed (1/10) t at hn
    linarith [PositiveMomentCurve.speed_ge_half t]
  have hmeasure : boundaryMeasure a = (OMA.S_mo_229107.curveArcLength (curve a)).withDensity
      (fun z ↦ ENNReal.ofReal (density a z)) :=
    boundaryMeasure_eq_arcLength_withDensity
  have hnonzero : boundaryMeasure a ≠ 0 := by
    intro he
    simpa [he] using boundaryMeasure_univ a
  obtain ⟨c, r, hcircle⟩ := h (curve a) (boundaryMeasure a) (density a) hsmooth hinj hregular
    (continuous_density a).continuousOn hmeasure hnonzero (boundaryMeasure_positive_moment a)
  obtain ⟨z, hz, hnot⟩ := not_circle a (by norm_num [a]) c r
  have hmem : curve a z ∈ sphere c r := by
    rw [← hcircle]
    exact mem_image_of_mem _ hz
  exact hnot (by simpa [mem_sphere, dist_eq_norm] using hmem)
