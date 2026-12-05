import OMAReductions.R_aist_optimal_komlos_constant_R1
import Mathlib

/-!
For the centered cosine translates, express the overlap using their geometric mean
and the sum of the coordinate log-likelihood ratios. Each normalized geometric-mean
law is more concentrated on centered intervals than a Student law. The Student
law is a Gaussian variance mixture, so convolution and Jensen's inequality give
a Gaussian lower bound on the overlap.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal

namespace KomlosGaussianComparison

noncomputable section

/-- The one-dimensional integral of the geometric mean of the translated densities. -/
private def affinity (a : ℝ) : ℝ := ((π - a) * cos a + sin a) / π

private lemma affinity_deriv (a : ℝ) :
    HasDerivAt affinity (-((π - a) * sin a) / π) a := by
  convert (((hasDerivAt_const a π).sub (hasDerivAt_id a)).mul (hasDerivAt_cos a) |>.add
    (hasDerivAt_sin a)).div_const π using 1
  all_goals first | rfl | simp [Pi.sub_apply]

private lemma trigAux (b : ℝ) (hb : b ∈ Icc 0 (π / 2)) :
    0 ≤ ((π / 2) ^ 2 - b ^ 2) * sin b - 2 * b * cos b := by
  let f (x : ℝ) := ((π / 2) ^ 2 - x ^ 2) * sin x - 2 * x * cos x
  have hd (x : ℝ) : HasDerivAt f (((π / 2) ^ 2 - x ^ 2 - 2) * cos x) x := by
    convert (((hasDerivAt_const x ((π / 2) ^ 2)).sub ((hasDerivAt_id x).pow 2)).mul
      (hasDerivAt_sin x)).sub (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_cos x)) using 1
    all_goals first | rfl | (simp [Pi.sub_apply]; ring)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f (π / 2) = 0 := by simp [f]
  change 0 ≤ f b
  by_cases h : 0 ≤ (π / 2) ^ 2 - b ^ 2 - 2
  · rw [← h0]
    apply monotoneOn_of_deriv_nonneg (D := Icc 0 b) (convex_Icc ..) hc.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x).deriv]
      have he := mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le hb.1)
      exact mul_nonneg (by nlinarith) (cos_nonneg_of_mem_Icc
        ⟨by linarith [hx.1, pi_pos], hx.2.le.trans hb.2⟩)
    · exact ⟨le_rfl, hb.1⟩
    · exact ⟨hb.1, le_rfl⟩
    · exact hb.1
  · rw [← h1]
    apply antitoneOn_of_deriv_nonpos (D := Icc b (π / 2)) (convex_Icc ..) hc.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x).deriv]
      have he := mul_nonneg (sub_nonneg.mpr hx.1.le) (add_nonneg (hb.1.trans hx.1.le) hb.1)
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, hx.1, pi_pos], hx.2.le⟩)
    · exact ⟨le_rfl, hb.2⟩
    · exact ⟨hb.2, le_rfl⟩
    · exact hb.2

private lemma affinity_ge (a : ℝ) (ha : a ∈ Icc 0 (π / 2)) :
    exp (-(a ^ 2) / 2) ≤ affinity a := by
  let f (x : ℝ) := exp (x ^ 2 / 2) * affinity x
  have hd (x : ℝ) : HasDerivAt f
      (exp (x ^ 2 / 2) * ((π - x) * x * cos x - (π - 2 * x) * sin x) / π) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 2).exp.mul (affinity_deriv x)) using 1
    all_goals first | rfl | (simp [affinity]; ring)
  have hm : MonotoneOn f (Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x).deriv]
      apply div_nonneg (mul_nonneg (exp_pos _).le _) pi_pos.le
      have ht := trigAux (π / 2 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [sin_pi_div_two_sub, cos_pi_div_two_sub] at ht
      have he : (π - x) * x * cos x - (π - 2 * x) * sin x =
          ((π / 2) ^ 2 - (π / 2 - x) ^ 2) * cos x - 2 * (π / 2 - x) * sin x := by ring
      rwa [he]
  have h := hm ⟨le_rfl, by positivity⟩ ha ha.1
  have h0 : f 0 = 1 := by simp [f, affinity, pi_ne_zero]
  rw [h0] at h
  change 1 ≤ exp (a ^ 2 / 2) * affinity a at h
  calc
    exp (-(a ^ 2) / 2) = (exp (a ^ 2 / 2))⁻¹ := by rw [← exp_neg]; congr 1; ring
    _ ≤ affinity a := (inv_le_iff_one_le_mul₀ (exp_pos _)).2 (by simpa only [mul_comm] using h)

private def amp (x : ℝ) : ℝ := if |x| < π / 2 then cos x else 0

private lemma amp_nonneg (x : ℝ) : 0 ≤ amp x := by
  unfold amp
  split_ifs with h
  · exact (cos_pos_of_mem_Ioo (abs_lt.mp h)).le
  · exact le_rfl

private lemma amp_measurable : Measurable amp := by
  apply Measurable.ite _ continuous_cos.measurable measurable_const
  exact measurableSet_lt continuous_abs.measurable measurable_const

private lemma amp_even (x : ℝ) : amp (-x) = amp x := by simp [amp, cos_neg]

private def weight (δ x : ℝ) : ℝ := (2 / π) * (amp (x - δ) * amp (x + δ))

private def score (δ x : ℝ) : ℝ := (log (amp (x - δ)) - log (amp (x + δ))) / 2

private lemma weight_measurable (δ : ℝ) : Measurable (weight δ) := by
  unfold weight
  exact measurable_const.mul ((amp_measurable.comp (by fun_prop)).mul
    (amp_measurable.comp (by fun_prop)))

private lemma score_measurable (δ : ℝ) : Measurable (score δ) := by
  unfold score
  exact ((amp_measurable.comp (by fun_prop)).log.sub
    (amp_measurable.comp (by fun_prop)).log).div_const _

private lemma weight_nonneg (δ x : ℝ) : 0 ≤ weight δ x := by
  unfold weight
  positivity [amp_nonneg (x - δ), amp_nonneg (x + δ)]

private lemma weight_int {δ : ℝ} (hδ : δ ∈ Icc 0 (π / 4)) :
    Integrable (weight δ) ∧ (∫ x, weight δ x) = affinity (2 * δ) := by
  let b := π / 2 - δ
  have hb : 0 < b := by dsimp [b]; linarith [hδ.2, pi_pos]
  have he : weight δ = (Ioo (-b) b).indicator
      (fun x => (cos (2 * x) + cos (2 * δ)) / π) := by
    funext x
    have hh : (|x - δ| < π / 2 ∧ |x + δ| < π / 2) ↔ x ∈ Ioo (-b) b := by
      simp only [abs_lt, mem_Ioo, b]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨by linarith [hδ.1], by linarith [hδ.1]⟩,
          by linarith [hδ.1], by linarith [hδ.1]⟩
    by_cases hx : x ∈ Ioo (-b) b
    · obtain ⟨h₁, h₂⟩ := hh.mpr hx
      rw [weight, amp, amp, if_pos h₁, if_pos h₂, indicator_of_mem hx]
      have hc (y : ℝ) : cos (2 * y) = 2 * cos y ^ 2 - 1 := by rw [two_mul, cos_add]; nlinarith [sin_sq_add_cos_sq y]
      rw [hc, hc, cos_sub, cos_add]
      have hx' : sin x ^ 2 = 1 - cos x ^ 2 := by nlinarith [sin_sq_add_cos_sq x]
      have hδ' : sin δ ^ 2 = 1 - cos δ ^ 2 := by nlinarith [sin_sq_add_cos_sq δ]
      ring_nf
      rw [hx', hδ']
      ring
    · rw [indicator_of_notMem hx, weight]
      by_cases h₁ : |x - δ| < π / 2
      · have h₂ : ¬ |x + δ| < π / 2 := fun h₂ => hx (hh.mp ⟨h₁, h₂⟩)
        simp [amp, h₂]
      · simp [amp, h₁]
  have hc : Continuous fun x => (cos (2 * x) + cos (2 * δ)) / π := by fun_prop
  rw [he, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  refine ⟨hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun y => (sin (2 * y) / 2 + y * cos (2 * δ)) / π)
      ((cos (2 * x) + cos (2 * δ)) / π) x := by
    convert (((((hasDerivAt_id x).const_mul 2).sin).div_const 2).add
      ((hasDerivAt_id x).mul_const (cos (2 * δ)))).div_const π using 1
    all_goals first | rfl | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  rw [show 2 * -b = -(2 * b) by ring, sin_neg,
    show 2 * b = π - (2 * δ) by dsimp [b]; ring, sin_pi_sub]
  unfold affinity
  dsimp [b]
  ring


private def density {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

private lemma density_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    ∫ x, f x ∂density μ w = ∫ x, w x * f x ∂μ := by
  rw [density, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp [ENNReal.toReal_ofReal, hn, smul_eq_mul]

private lemma density_prob {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hi : Integrable w μ) (hn : ∀ x, 0 ≤ w x) (he : ∫ x, w x ∂μ = 1) :
    IsProbabilityMeasure (density μ w) := by
  constructor
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), he, ENNReal.ofReal_one]

private lemma integrable_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) :
    Integrable f μ :=
  (integrable_const b).mono' hf.aestronglyMeasurable (.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hb x)

private def Radial (f : ℝ → ℝ) : Prop := ∀ ⦃x y⦄, |x| ≤ |y| → f y ≤ f x

private lemma Radial.even {f : ℝ → ℝ} (hf : Radial f) (x : ℝ) : f (-x) = f x :=
  le_antisymm (hf (by rw [abs_neg])) (hf (by rw [abs_neg]))

private structure Profile (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  radial : Radial f

private lemma Profile.integrable {f : ℝ → ℝ} (hf : Profile f) {μ : Measure ℝ}
    [IsFiniteMeasure μ] : Integrable f μ :=
  integrable_bounded hf.meas fun x => by simpa [abs_of_nonneg (hf.nonneg x)] using hf.le_one x

private def smooth (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f (x + y) ∂μ

private lemma smooth_meas {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (smooth μ f) := by
  have hm : Measurable fun p : ℝ × ℝ => f (p.1 + p.2) := hf.comp (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma smooth_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Profile f) (x : ℝ) : 0 ≤ smooth μ f x ∧ smooth μ f x ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => hf.nonneg _), ?_⟩
  simpa [smooth] using (integral_mono_of_nonneg (μ := μ) (.of_forall fun _ => hf.nonneg _)
    (integrable_const (1 : ℝ)) (.of_forall fun _ => hf.le_one _))

private lemma integral_reflect (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, f (a - x)) = ∫ x, f x := by
  calc
    (∫ x, f (a - x)) = ∫ x, f (-x + a) := by simp [sub_eq_add_neg, add_comm]
    _ = ∫ x, f (x + a) := integral_neg_eq_self (fun x : ℝ => f (x + a)) volume
    _ = ∫ x, f x := (measurePreserving_add_right volume a).integral_comp
      (MeasurableEquiv.addRight a).measurableEmbedding f

private lemma smooth_radial_density {w f : ℝ → ℝ}
    (hw : Measurable w) (hwi : Integrable w) (hwn : ∀ x, 0 ≤ w x) (hwr : Radial w)
    (hf : Profile f) : Radial (smooth (density volume w) f) := by
  have hi (x : ℝ) : Integrable fun y => w y * f (x + y) := by
    rw [show (fun y => w y * f (x + y)) = (fun y => f (x + y) * w y) by
      funext y; ring]
    exact hwi.bdd_mul (hf.meas.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)
  have he (x : ℝ) : smooth (density volume w) f (-x) = smooth (density volume w) f x := by
    simp only [smooth, density_integral hw hwn]
    rw [← integral_reflect 0 (fun y => w y * f (-x + y))]
    simp only [zero_sub, hwr.even, ← neg_add, hf.radial.even]
  have hab (x : ℝ) : smooth (density volume w) f |x| = smooth (density volume w) f x := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), he]
  intro a b hab'
  rw [← hab a, ← hab b]
  let x := |a|
  let y := |b|
  have hxy : x ≤ y := hab'
  change smooth (density volume w) f y ≤ smooth (density volume w) f x
  simp only [smooth, density_integral hw hwn]
  set g : ℝ → ℝ := fun u => w u * f (x + u) - w u * f (y + u)
  have hgi : Integrable g := (hi x).sub (hi y)
  have href : MeasurePreserving (fun u : ℝ => -x - y - u) volume volume := by
    have H := (measurePreserving_add_right (volume : Measure ℝ) (-x-y)).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    convert H using 1
    funext u
    dsimp [Function.comp_def]
    ring
  have hri : Integrable (fun u : ℝ => g (-x - y - u)) :=
    href.integrable_comp_of_integrable hgi
  have hp (u : ℝ) : 0 ≤ g u + g (-x - y - u) := by
    have e₁ : x + (-x - y - u) = -(y + u) := by ring
    have e₂ : y + (-x - y - u) = -(x + u) := by ring
    have e₃ : -x - y - u = -(x + y + u) := by ring
    dsimp only [g]
    rw [e₁, e₂, e₃, hwr.even, hf.radial.even, hf.radial.even,
      show w u * f (x + u) - w u * f (y + u) +
        (w (x + y + u) * f (y + u) - w (x + y + u) * f (x + u)) =
        (w u - w (x + y + u)) * (f (x + u) - f (y + u)) by ring]
    have hsum : 0 ≤ x + y := add_nonneg (abs_nonneg _) (abs_nonneg _)
    by_cases h : 0 ≤ x + y + 2 * u
    · apply mul_nonneg (sub_nonneg.mpr (hwr ?_)) (sub_nonneg.mpr (hf.radial ?_))
      · apply sq_le_sq.mp
        nlinarith [mul_nonneg hsum h]
      · apply sq_le_sq.mp
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy) h]
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hwr ?_))
        (sub_nonpos.mpr (hf.radial ?_))
      · apply sq_le_sq.mp
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hsum (le_of_not_ge h)]
      · apply sq_le_sq.mp
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (le_of_not_ge h)]
  have hs := integral_nonneg (μ := (volume : Measure ℝ)) (f := fun u => g u + g (-x - y - u)) hp
  rw [integral_add hgi hri, integral_reflect] at hs
  have hg : (∫ u, g u) = (∫ u, w u * f (x + u)) - ∫ u, w u * f (y + u) :=
    integral_sub (hi x) (hi y)
  linarith

private lemma integral_sub_sub_add {μ : Measure ℝ} {a b c d : ℝ → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ x, a x - b x - c x + d x ∂μ) =
      (∫ x, a x ∂μ) - (∫ x, b x ∂μ) - (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  calc
    _ = (∫ x, (a - b - c) x ∂μ) + ∫ x, d x ∂μ := by
      simpa only [Pi.sub_apply] using integral_add ((ha.sub hb).sub hc) hd
    _ = _ := by
      have h₁ : (∫ x, (a - b - c) x ∂μ) = (∫ x, (a - b) x ∂μ) - ∫ x, c x ∂μ :=
        integral_sub (ha.sub hb) hc
      have h₂ : (∫ x, (a - b) x ∂μ) = (∫ x, a x ∂μ) - ∫ x, b x ∂μ :=
        integral_sub ha hb
      rw [h₁, h₂]

private lemma covariance_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {r f : ℝ → ℝ}
    (hf : Profile f) (hr : Radial r) (hri : Integrable r μ) :
    (∫ x, r x ∂μ) * (∫ x, f x ∂μ) ≤ ∫ x, r x * f x ∂μ := by
  have hrf := hri.bdd_mul hf.meas.aestronglyMeasurable
    (c := 1) (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)]; exact hf.le_one x)
  have hrf' : Integrable (fun x => r x * f x) μ := by simpa [mul_comm] using hrf
  set R := ∫ x, r x ∂μ
  set F := ∫ x, f x ∂μ
  set P := ∫ x, r x * f x ∂μ
  have h (x : ℝ) : 0 ≤ r x * f x - r x * F - R * f x + P := by
    have hnn (y : ℝ) : 0 ≤ (r x - r y) * (f x - f y) := by
      rcases le_total |x| |y| with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hr h)) (sub_nonneg.mpr (hf.radial h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr h))
          (sub_nonpos.mpr (hf.radial h))
    have hpos : 0 ≤ (∫ y, r x * f x - r x * f y - r y * f x + r y * f y ∂μ) := by
      apply integral_nonneg
      intro y
      change 0 ≤ r x * f x - r x * f y - r y * f x + r y * f y
      linarith only [hnn y]
    rw [integral_sub_sub_add (integrable_const _) (hf.integrable.const_mul _) (hri.mul_const _) hrf',
      integral_const_mul, integral_mul_const, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hpos
    rw [integral_const_mul] at hpos
    exact hpos
  have hh : 0 ≤ (∫ x, r x * f x - r x * F - R * f x + P ∂μ) := integral_nonneg h
  rw [integral_sub_sub_add hrf' (hri.mul_const _) (hf.integrable.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hh
  change 0 ≤ P - R * F - R * F + P at hh
  linarith

private def supportInterval (δ : ℝ) : Set ℝ := Ioo (-(π / 2 - δ)) (π / 2 - δ)

private lemma in_supportInterval {δ x : ℝ} (hd : 0 ≤ δ) :
    x ∈ supportInterval δ ↔ |x - δ| < π / 2 ∧ |x + δ| < π / 2 := by
  simp only [supportInterval, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hl, _⟩, _, hu⟩
    exact ⟨by linarith, by linarith⟩

private theorem score_local {δ : ℝ} {x : ℝ} (hd : 0 ≤ δ)
    (hx : x ∈ supportInterval δ) :
    score δ x = (log (cos (x - δ)) - log (cos (x + δ))) / 2 := by
  obtain ⟨hl, hu⟩ := (in_supportInterval hd).mp hx
  simp only [score, amp, if_pos hl, if_pos hu]

private lemma weight_outside {δ x : ℝ} (hd : 0 ≤ δ) (hx : x ∉ supportInterval δ) :
    weight δ x = 0 := by
  by_cases h : |x - δ| < π / 2
  · have h' : ¬ |x + δ| < π / 2 := fun h' => hx ((in_supportInterval hd).mpr ⟨h, h'⟩)
    simp [weight, amp, h']
  · simp [weight, amp, h]

private lemma score_deriv {δ x : ℝ} (hd : 0 ≤ δ) (hx : x ∈ supportInterval δ) :
    HasDerivAt (score δ) (sin δ * cos δ / (cos (x - δ) * cos (x + δ))) x := by
  obtain ⟨hl, hu⟩ := (in_supportInterval hd).mp hx
  have hn₁ := (cos_pos_of_mem_Ioo (abs_lt.mp hl)).ne'
  have hn₂ := (cos_pos_of_mem_Ioo (abs_lt.mp hu)).ne'
  have h₁ := (((hasDerivAt_id x).sub_const δ).cos).log hn₁
  have h₂ := (((hasDerivAt_id x).add_const δ).cos).log hn₂
  have hv : (-sin (x - δ) / cos (x - δ) - -sin (x + δ) / cos (x + δ)) / 2 =
      sin δ * cos δ / (cos (x - δ) * cos (x + δ)) := by
    field_simp
    have H := sin_sub (x + δ) (x - δ)
    rw [show (x + δ) - (x - δ) = 2 * δ by ring, sin_two_mul] at H
    linear_combination -H
  apply HasDerivAt.congr_of_eventuallyEq
    (by simpa only [id_eq, Pi.sub_apply, mul_one, hv] using (h₁.sub h₂).div_const 2)
  have hopen : IsOpen (supportInterval δ) := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact score_local hd hy

private lemma score_image {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 4) :
    score δ '' supportInterval δ = univ := by
  apply Set.eq_univ_of_forall
  intro z
  let b := π / 2 - δ
  have hb : 0 < b := by dsimp [b]; linarith [pi_pos]
  let r := exp (2 * z)
  have hr : 0 < r := exp_pos _
  let f (x : ℝ) := cos (x - δ) - r * cos (x + δ)
  have hc : Continuous f := by unfold f; fun_prop
  have hh : 0 < sin (2 * δ) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hl : f (-b) < 0 := by
    dsimp [f]
    rw [show -b - δ = -(π / 2) by dsimp [b]; ring, cos_neg, cos_pi_div_two,
      show -b + δ = -(π / 2 - 2 * δ) by dsimp [b]; ring, cos_neg, cos_pi_div_two_sub]
    linarith [mul_pos hr hh]
  have hu : 0 < f b := by
    dsimp [f]
    rw [show b + δ = π / 2 by dsimp [b]; ring, cos_pi_div_two,
      show b - δ = π / 2 - 2 * δ by dsimp [b]; ring, cos_pi_div_two_sub, mul_zero, sub_zero]
    exact hh
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
    hc.continuousOn (show 0 ∈ Icc (f (-b)) (f b) from ⟨hl.le, hu.le⟩)
  have hx' : x ∈ supportInterval δ := by
    change -b < x ∧ x < b
    exact ⟨hx.1.lt_of_ne (by rintro rfl; linarith), hx.2.lt_of_ne (by rintro rfl; linarith)⟩
  refine ⟨x, hx', ?_⟩
  have hcos₁ := cos_pos_of_mem_Ioo (abs_lt.mp ((in_supportInterval hδ.le).mp hx').1)
  have hcos₂ := cos_pos_of_mem_Ioo (abs_lt.mp ((in_supportInterval hδ.le).mp hx').2)
  rw [score_local hδ.le hx', ← log_div hcos₁.ne' hcos₂.ne',
    (div_eq_iff hcos₂.ne').mpr (sub_eq_zero.mp hzero), show log r = 2 * z from log_exp _]
  ring

private def tiltedKernel (δ z : ℝ) : ℝ :=
  (2 / π) * (sin δ * cos δ) ^ 3 / (sinh z ^ 2 + sin δ ^ 2) ^ 2

private lemma tiltedKernel_meas (δ : ℝ) : Measurable (tiltedKernel δ) := by
  unfold tiltedKernel
  fun_prop

private lemma tiltedKernel_nonneg {δ : ℝ} (hδ : δ ∈ Icc 0 (π / 4)) (z : ℝ) :
    0 ≤ tiltedKernel δ z := by
  have hs : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ.1 (by linarith [hδ.2, pi_pos])
  have hc : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩
  unfold tiltedKernel
  positivity

private lemma tiltedKernel_radial {δ : ℝ} (hδ : δ ∈ Icc 0 (π / 4)) : Radial (tiltedKernel δ) := by
  have hs : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ.1 (by linarith [hδ.2, pi_pos])
  have hc : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩
  have he (x : ℝ) : sinh x ^ 2 = sinh |x| ^ 2 := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), sinh_neg, neg_sq]
  intro x y h
  unfold tiltedKernel
  rw [he x, he y]
  by_cases hh : sinh |x| ^ 2 + sin δ ^ 2 = 0
  · have hs0 : sin δ = 0 := by nlinarith [sq_nonneg (sinh |x|)]
    simp [hs0]
  · have hm := sinh_le_sinh.mpr h
    have hnx := sinh_nonneg_iff.mpr (abs_nonneg x)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr)

/-- Under the geometric-mean weight, the change to one quarter of the log-likelihood ratio
has density proportional to the inverse square of sinh²(z) + sin²(δ). -/
private lemma tiltedKernel_transform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 4) (f : ℝ → ℝ) :
    (∫ z, tiltedKernel δ z * f z) = ∫ x, weight δ x * f (score δ x) := by
  have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ (by linarith [pi_pos])
  have hc : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  let D (x : ℝ) := sin δ * cos δ / (cos (x - δ) * cos (x + δ))
  have hd (x : ℝ) (hx : x ∈ supportInterval δ) : HasDerivAt (score δ) (D x) x :=
    score_deriv hδ.le hx
  have hm : StrictMonoOn (score δ) (supportInterval δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · simp only [interior_Ioo]
      intro x hx
      rw [(hd x hx).deriv]
      have h₁ := cos_pos_of_mem_Ioo (abs_lt.mp ((in_supportInterval hδ.le).mp hx).1)
      have h₂ := cos_pos_of_mem_Ioo (abs_lt.mp ((in_supportInterval hδ.le).mp hx).2)
      exact div_pos (mul_pos hs hc) (mul_pos h₁ h₂)
  have ht := integral_image_eq_integral_abs_deriv_smul (s := supportInterval δ) measurableSet_Ioo
    (fun x hx => (hd x hx).hasDerivWithinAt) hm.injOn (fun z => tiltedKernel δ z * f z)
  rw [score_image hδ hδ', Measure.restrict_univ] at ht
  rw [ht, ← setIntegral_congr_fun (s := supportInterval δ) (f := fun x => weight δ x * f (score δ x))
    measurableSet_Ioo]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [weight_outside hδ.le hx, zero_mul]
  · intro x hx
    obtain ⟨hl, hu⟩ := (in_supportInterval hδ.le).mp hx
    let A := cos (x - δ)
    let B := cos (x + δ)
    let z := score δ x
    have ha : 0 < A := cos_pos_of_mem_Ioo (abs_lt.mp hl)
    have hb : 0 < B := cos_pos_of_mem_Ioo (abs_lt.mp hu)
    have hz : exp (2 * z) = A / B := by
      rw [show 2 * z = log A - log B by rw [show z = score δ x from rfl, score_local hδ.le hx]; dsimp [A, B]; ring,
        ← log_div ha.ne' hb.ne', exp_log (div_pos ha hb)]
    have hsh : sinh z ^ 2 = (A - B) ^ 2 / (4 * A * B) := by
      have hn : exp (-z) = (exp z)⁻¹ := exp_neg _
      have hsq : exp z ^ 2 = A / B := by rw [← exp_nat_mul]; simpa using hz
      have hep : 0 < exp z := exp_pos _
      rw [sinh_eq, hn]
      field_simp
      nlinarith [show exp z ^ 2 * B = A from (eq_div_iff hb.ne').mp hsq,
        congrArg (fun t : ℝ => t ^ 2) ((eq_div_iff hb.ne').mp hsq),
        congrArg (fun t : ℝ => t * A) ((eq_div_iff hb.ne').mp hsq),
        congrArg (fun t : ℝ => t * B) ((eq_div_iff hb.ne').mp hsq)]
    have hden : sinh z ^ 2 + sin δ ^ 2 = (sin δ * cos δ) ^ 2 / (A * B) := by
      rw [hsh]
      field_simp
      dsimp [A, B]
      rw [cos_sub, cos_add]
      have hx' : sin x ^ 2 = 1 - cos x ^ 2 := by nlinarith [sin_sq_add_cos_sq x]
      have hd' : cos δ ^ 2 = 1 - sin δ ^ 2 := by nlinarith [sin_sq_add_cos_sq δ]
      ring_nf
      rw [hx', hd']
      ring
    change (2 / π) * (amp (x - δ) * amp (x + δ)) * f z =
      |sin δ * cos δ / (A * B)| * (tiltedKernel δ z * f z)
    rw [amp, amp, if_pos hl, if_pos hu, abs_of_pos (div_pos (mul_pos hs hc) (mul_pos ha hb)),
      tiltedKernel, hden]
    change (2 / π) * (A * B) * f z = _
    field_simp

private lemma tiltedKernel_int {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 4) :
    Integrable (tiltedKernel δ) ∧ (∫ z, tiltedKernel δ z) = affinity (2 * δ) := by
  have he : (∫ z, tiltedKernel δ z) = affinity (2 * δ) := by
    simpa using (tiltedKernel_transform hδ hδ' (fun _ => 1)).trans
      (by simpa using (weight_int ⟨hδ.le, hδ'⟩).2)
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  have hp := (exp_pos _).trans_le (affinity_ge (2 * δ) ⟨by positivity, by linarith⟩)
  linarith

private def gammaMix := gammaMeasure (3 / 2) 1

private instance : IsProbabilityMeasure gammaMix :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private lemma gammaMix_ae : ∀ᵐ t ∂gammaMix, 0 < t := by
  rw [ae_iff]
  rw [show {a : ℝ | ¬ 0 < a} = Iic 0 by ext x; simp]
  rw [gammaMix, gammaMeasure, withDensity_apply _ measurableSet_Iic, ← restrict_Iio_eq_restrict_Iic,
    lintegral_gammaPDF_of_nonpos le_rfl]

private def variance (s t : ℝ) : ℝ≥0 := ⟨s ^ 2 / (2 * |t|), by positivity⟩

private lemma variance_meas (s : ℝ) : Measurable (variance s) := by
  unfold variance
  exact Measurable.subtype_mk (by fun_prop)

private lemma variance_coe (s t : ℝ) : (variance s t : ℝ) = s ^ 2 / (2 * |t|) := rfl

private lemma variance_real_meas (s : ℝ) : Measurable (fun t => (variance s t : ℝ)) := by
  simp only [variance_coe]
  fun_prop

private lemma gamma_coeff : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  ring

private lemma gammaMix_pdf_pos {t : ℝ} (ht : 0 < t) :
    gammaPDFReal (3 / 2) 1 t = √t / Gamma (3 / 2) * exp (-t) := by
  unfold gammaPDFReal
  rw [if_pos ht.le, one_rpow, one_mul, sqrt_eq_rpow]
  norm_num
  ring

private lemma gammaMix_change (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaMix = ∫ t in Ioi 0, (√t / Gamma (3 / 2) * exp (-t)) * f t := by
  rw [show gammaMix = density volume (gammaPDFReal (3 / 2) 1) from rfl, density_integral
    (measurable_gammaPDFReal _ _) (gammaPDFReal_nonneg (by norm_num) (by norm_num))]
  have he : ∀ᵐ t ∂(volume : Measure ℝ), gammaPDFReal (3 / 2) 1 t * f t =
      (Ioi (0 : ℝ)).indicator (fun t => (√t / Gamma (3 / 2) * exp (-t)) * f t) t := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      rw [show {a : ℝ | ¬ a ≠ 0} = {(0 : ℝ)} by ext x; simp, measure_singleton]
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hn | hp
    · simp [gammaPDFReal, not_le.mpr hn, indicator_of_notMem (s := Ioi 0) (not_lt.mpr hn.le)]
    · rw [gammaMix_pdf_pos hp, indicator_of_mem (s := Ioi 0) hp]
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioi]

/-- A gamma variable of shape 3/2 gives a Gaussian mixing variance with mean s². -/
private lemma variance_mean (s : ℝ) :
    Integrable (fun t => (variance s t : ℝ)) gammaMix ∧
      (∫ t, (variance s t : ℝ) ∂gammaMix) = s ^ 2 := by
  by_cases hs : s = 0
  · subst s
    simp [variance_coe]
  have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := 1) (by norm_num) (by norm_num)
  norm_num [Gamma_one_half_eq] at hg
  have he : (∫ t, (variance s t : ℝ) ∂gammaMix) = s ^ 2 := by
    rw [gammaMix_change]
    calc
      _ = ∫ t in Ioi (0 : ℝ), (s ^ 2 / (2 * Gamma (3 / 2))) * (t ^ (-(1/2) : ℝ) * exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htp : 0 < t := ht
        simp only [variance_coe, abs_of_pos htp, sqrt_eq_rpow, rpow_neg htp.le]
        have hr : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by rw [← sqrt_eq_rpow, sq_sqrt htp.le]
        field_simp
        exact hr
      _ = s ^ 2 := by
        rw [integral_const_mul, hg, gamma_coeff]
        field_simp [Real.sqrt_ne_zero'.mpr pi_pos]
  refine ⟨?_, he⟩
  by_contra hn
  exact (pow_ne_zero 2 hs) (he.symm.trans (integral_undef hn))

private def studentKernel (s x : ℝ) : ℝ := (2 * s ^ 3 / π) / (s ^ 2 + x ^ 2) ^ 2

private lemma studentKernel_meas (s : ℝ) : Measurable (studentKernel s) := by
  unfold studentKernel
  fun_prop

private lemma studentKernel_pos {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < studentKernel s x := by unfold studentKernel; positivity

private lemma gaussianMix_pdf {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianPDFReal 0 (variance s t) x =
      √t / (s * √π) * exp (-(x ^ 2 / s ^ 2 * t)) := by
  have hn : 0 < √t := sqrt_pos.2 ht
  have hpn : 0 < √π := sqrt_pos.2 pi_pos
  have hq : 2 * π * (variance s t : ℝ) = π * s ^ 2 / t := by
    simp only [variance_coe, abs_of_pos ht]
    field_simp
  have hq' : 2 * (variance s t : ℝ) = s ^ 2 / t := by
    simp only [variance_coe, abs_of_pos ht]
    ring
  rw [gaussianPDFReal, sub_zero, hq, hq', sqrt_div (by positivity), sqrt_mul pi_pos.le,
    sqrt_sq hs.le]
  congr 1 <;> field_simp

private lemma student_mix_density {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ t, gaussianPDFReal 0 (variance s t) x ∂gammaMix) = studentKernel s x := by
  have hcoef : 0 < 1 + x ^ 2 / s ^ 2 := by positivity
  have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + x ^ 2 / s ^ 2)
    (by norm_num) hcoef
  norm_num [Gamma_two] at hg
  rw [gammaMix_change]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (s * √π * Gamma (3 / 2))⁻¹ *
        (t * exp (-((1 + x ^ 2 / s ^ 2) * t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have htp : 0 < t := ht
      dsimp only
      rw [gaussianMix_pdf hs htp]
      have he : -((1 + x ^ 2 / s ^ 2) * t) = -t + -(x ^ 2 / s ^ 2 * t) := by ring
      rw [he, exp_add]
      calc
        _ = (s * √π * Gamma (3 / 2))⁻¹ *
            (√t ^ 2 * (exp (-t) * exp (-(x ^ 2 / s ^ 2 * t)))) := by ring
        _ = _ := by rw [sq_sqrt htp.le]
    _ = studentKernel s x := by
      rw [integral_const_mul, hg, gamma_coeff, studentKernel]
      have hp : √π ^ 2 = π := sq_sqrt pi_pos.le
      field_simp
      nlinarith [congrArg (fun z : ℝ => s ^ 3 * z) hp]

private lemma gaussianMix_prod_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => gaussianPDFReal 0 (variance s p.1) p.2)
      (gammaMix.prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => gaussianPDFReal 0 (variance s p.1) p.2) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((variance_meas s).comp measurable_fst |>.prodMk measurable_snd))
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨.of_forall fun t => integrable_gaussianPDFReal 0 (variance s t), ?_⟩
  refine (integrable_const (1 : ℝ)).congr ?_
  filter_upwards [gammaMix_ae] with t ht
  have hv : variance s t ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change s ^ 2 / (2 * |t|) ≠ 0
    positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
    integral_gaussianPDFReal_eq_one _ hv]

private lemma studentKernel_int {s : ℝ} (hs : 0 < s) :
    Integrable (studentKernel s) ∧ (∫ x, studentKernel s x) = 1 := by
  have hi := gaussianMix_prod_integrable s hs
  have hG : ∀ᵐ t ∂gammaMix, (∫ x, gaussianPDFReal 0 (variance s t) x) = 1 := by
    filter_upwards [gammaMix_ae] with t ht
    apply integral_gaussianPDFReal_eq_one
    apply NNReal.coe_ne_zero.mp
    change s ^ 2 / (2 * |t|) ≠ 0
    positivity
  refine ⟨by simpa only [student_mix_density hs] using hi.integral_prod_right, ?_⟩
  simp_rw [← student_mix_density hs]
  rw [← integral_prod_symm _ hi, integral_prod _ hi, integral_congr_ae hG]
  simp

private def student (s : ℝ) : Measure ℝ := density volume (studentKernel s)

private lemma student_prob {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (student s) :=
  density_prob (studentKernel_int hs).1 (fun _ => (studentKernel_pos hs _).le) (studentKernel_int hs).2

private lemma student_mix {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Profile f) :
    (∫ x, f x ∂student s) = ∫ t, ∫ x, f x ∂gaussianReal 0 (variance s t) ∂gammaMix := by
  rw [student, density_integral (studentKernel_meas s) (fun _ => (studentKernel_pos hs _).le)]
  have hi := (gaussianMix_prod_integrable s hs).bdd_mul
    (f := fun p : ℝ × ℝ => f p.2) (c := 1) (hf.meas.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  simp_rw [integral_const_mul, student_mix_density hs] at he
  rw [show (fun x => studentKernel s x * f x) = (fun x => f x * studentKernel s x) by
    funext; ring, he]
  apply integral_congr_ae
  filter_upwards [gammaMix_ae] with t ht
  have hv : variance s t ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change s ^ 2 / (2 * |t|) ≠ 0
    positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  congr 1
  funext x
  simp [smul_eq_mul, mul_comm]


private def mass (δ : ℝ) : ℝ := affinity (2 * |δ|)

private lemma mass_pos {δ : ℝ} (hd : |δ| ≤ π / 4) : 0 < mass δ :=
  (exp_pos _).trans_le (affinity_ge _ ⟨by positivity, by linarith⟩)

private lemma weight_abs (δ x : ℝ) :
    weight |δ| x = weight δ x := by
  by_cases h : 0 ≤ δ
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp [weight, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

private lemma normalizedWeight_prob {δ : ℝ} (hd : |δ| ≤ π / 4) :
    IsProbabilityMeasure (density volume (fun x => weight δ x / mass δ)) := by
  have he := weight_int (δ := |δ|) ⟨abs_nonneg _, hd⟩
  rw [show weight |δ| = weight δ from funext (weight_abs δ)] at he
  apply density_prob (he.1.div_const _) (fun x => div_nonneg (weight_nonneg _ _) (mass_pos hd).le)
  rw [integral_div, he.2, ← mass, div_self (mass_pos hd).ne']

private def tilted (δ : ℝ) : Measure ℝ :=
  if δ = 0 then Measure.dirac 0 else
    density volume (fun x => tiltedKernel |δ| x / mass δ)

private lemma tilted_prob {δ : ℝ} (hd : |δ| ≤ π / 4) : IsProbabilityMeasure (tilted δ) := by
  by_cases hz : δ = 0
  · rw [tilted, if_pos hz]
    infer_instance
  · rw [tilted, if_neg hz]
    have hi := tiltedKernel_int (abs_pos.mpr hz) hd
    exact density_prob (hi.1.div_const _) (fun x => div_nonneg
      (tiltedKernel_nonneg ⟨abs_nonneg _, hd⟩ _) (mass_pos hd).le)
      (by rw [integral_div, hi.2, ← mass, div_self (mass_pos hd).ne'])

private lemma tilted_profile {δ : ℝ} (hd : |δ| ≤ π / 4) {f : ℝ → ℝ} (hf : Profile f) :
    Profile (smooth (tilted δ) f) := by
  by_cases hz : δ = 0
  · rw [tilted, if_pos hz, show smooth (Measure.dirac 0) f = f by
      funext x; simp [smooth, integral_dirac]]
    exact hf
  · let := tilted_prob hd
    refine ⟨smooth_meas hf.meas, fun x => (smooth_bounds hf x).1, fun x => (smooth_bounds hf x).2, ?_⟩
    rw [tilted, if_neg hz]
    apply smooth_radial_density ((tiltedKernel_meas _).div_const _) ((tiltedKernel_int (abs_pos.mpr hz) hd).1.div_const _)
      (fun x => div_nonneg (tiltedKernel_nonneg ⟨abs_nonneg _, hd⟩ _) (mass_pos hd).le) _ hf
    intro x y h
    exact div_le_div_of_nonneg_right (tiltedKernel_radial ⟨abs_nonneg δ, hd⟩ h) (mass_pos hd).le

private lemma tilted_map {δ : ℝ} (hd : |δ| ≤ π / 4) :
    Measure.map (score δ) (density volume (fun x => weight δ x / mass δ)) = tilted δ := by
  let := normalizedWeight_prob hd
  let := tilted_prob hd
  let := Measure.isProbabilityMeasure_map (μ := density volume (fun x => weight δ x / mass δ))
    (score_measurable δ).aemeasurable
  by_cases hz : δ = 0
  · subst δ
    rw [tilted, if_pos rfl, show score 0 = (fun _ => 0) by funext x; simp [score],
      Measure.map_const, measure_univ, one_smul]
  rw [tilted, if_neg hz]
  apply Measure.ext
  intro t ht
  have hh (μ : Measure ℝ) : ∫ x, t.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real t := by
    rw [integral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]
  have hi : (∫ x, t.indicator (fun _ => (1 : ℝ)) x
        ∂Measure.map (score δ) (density volume (fun x => weight δ x / mass δ))) =
      ∫ x, t.indicator (fun _ => (1 : ℝ)) x ∂density volume (fun x => tiltedKernel |δ| x / mass δ) := by
    let f := t.indicator (fun _ => (1 : ℝ))
    have hm : Measurable f := measurable_const.indicator ht
    change (∫ x, f x ∂Measure.map (score δ) _) = ∫ x, f x ∂density volume _
    rw [integral_map (score_measurable δ).aemeasurable hm.aestronglyMeasurable,
      density_integral ((weight_measurable _).div_const _)
        (fun x => div_nonneg (weight_nonneg _ _) (mass_pos hd).le),
      density_integral ((tiltedKernel_meas _).div_const _)
        (fun x => div_nonneg (tiltedKernel_nonneg ⟨abs_nonneg _, hd⟩ _) (mass_pos hd).le)]
    simp_rw [div_mul_eq_mul_div, integral_div, tiltedKernel_transform (abs_pos.mpr hz) hd f]
    congr 1
    by_cases h : 0 ≤ δ
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), ← integral_reflect 0 (fun x => weight (-δ) x * f (score (-δ) x))]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      have ha : -x - -δ = -(x - δ) := by ring
      have hb : -x + -δ = -(x + δ) := by ring
      simp only [zero_sub, weight, score, ha, hb, amp_even]
  rw [hh, hh] at hi
  have : IsProbabilityMeasure (density volume (fun x => tiltedKernel |δ| x / mass δ)) := by
    simpa [tilted, hz] using tilted_prob hd
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun x => x * cosh x - sinh x) (t * sinh t) t := by
    convert (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)) using 1
    all_goals first | rfl | simp
  have hm : MonotoneOn (fun x => x * cosh x - sinh x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hd t).deriv]
      exact mul_nonneg ht.le (sinh_nonneg_iff.mpr ht.le)
  have := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl (0 : ℝ))) (show x ∈ Ici 0 from hx) hx
  simp only [zero_mul, sinh_zero, sub_zero, sub_nonneg] at this
  exact this

private lemma fraction_radial {s : ℝ} (hs : 0 < s) :
    Radial (fun x => (s ^ 2 + x ^ 2) / (s ^ 2 + sinh x ^ 2)) := by
  let f (x : ℝ) := (s ^ 2 + x ^ 2) / (s ^ 2 + sinh x ^ 2)
  have hd (x : ℝ) :
      HasDerivAt f ((2 * x * (s ^ 2 + sinh x ^ 2) -
        (s ^ 2 + x ^ 2) * (2 * sinh x * cosh x)) / (s ^ 2 + sinh x ^ 2) ^ 2) x := by
    convert (((hasDerivAt_id x).pow 2).const_add (s ^ 2)).div
      (((hasDerivAt_sinh x).pow 2).const_add (s ^ 2))
      (show s ^ 2 + sinh x ^ 2 ≠ 0 by positivity) using 1
    all_goals first | rfl | norm_num [Pi.pow_apply, id_eq]
  have ht : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hd x).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have hsx : 0 ≤ sinh x := sinh_nonneg_iff.mpr hx.le
      have h₁ : x ≤ sinh x * cosh x := (self_le_sinh_iff.mpr hx.le).trans
        (le_mul_of_one_le_right hsx (one_le_cosh x))
      have h₂ : x * sinh x ^ 2 ≤ x ^ 2 * sinh x * cosh x := by
        have := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hx.le) (mul_nonneg hx.le hsx)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)]
  have he (x : ℝ) : f |x| = f x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · simp [f, abs_of_neg (lt_of_not_ge hx), sinh_neg]
  intro x y h
  change f y ≤ f x
  rw [← he x, ← he y]
  exact ht (abs_nonneg x) (abs_nonneg y) h

private lemma tilted_compare {δ : ℝ} (hd : |δ| ≤ π / 4) (hz : δ ≠ 0)
    {f : ℝ → ℝ} (hf : Profile f) :
    (∫ x, f x ∂student (sin |δ|)) ≤ ∫ x, f x ∂tilted δ := by
  let s := sin |δ|
  have hδ := abs_pos.mpr hz
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hδ (by linarith [pi_pos])
  have hc : 0 < cos |δ| := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  let r (x : ℝ) := (cos |δ| ^ 3 / mass δ) *
    ((s ^ 2 + x ^ 2) / (s ^ 2 + sinh x ^ 2)) ^ 2
  have hfactor (x : ℝ) : r x * studentKernel s x = tiltedKernel |δ| x / mass δ := by
    have h₁ : 0 < s ^ 2 + x ^ 2 := by positivity
    have h₂ : 0 < s ^ 2 + sinh x ^ 2 := by positivity
    have hm := mass_pos hd
    unfold r studentKernel tiltedKernel
    change _ = 2 / π * (s * cos |δ|) ^ 3 / (sinh x ^ 2 + s ^ 2) ^ 2 / mass δ
    rw [add_comm (sinh x ^ 2)]
    field_simp
  have hnn : ∀ x, 0 ≤ r x := by
    intro x
    unfold r
    positivity [mass_pos hd]
  have hrm : Measurable r := by unfold r; fun_prop
  have hr : Radial r := by
    intro x y h
    unfold r
    apply mul_le_mul_of_nonneg_left _ (by positivity [mass_pos hd])
    apply pow_le_pow_left₀ (by positivity) (fraction_radial hs h)
  let := student_prob hs
  have hri : Integrable r (student s) := integrable_bounded hrm (b := r 0) (fun x => by
    rw [abs_of_nonneg (hnn x)]
    exact hr (by simp))
  have hm : (∫ x, r x ∂student s) = 1 := by
    rw [student, density_integral (studentKernel_meas _) (fun x => (studentKernel_pos hs x).le)]
    simp_rw [mul_comm (studentKernel s _), hfactor, integral_div,
      (tiltedKernel_int hδ hd).2]
    exact div_self (mass_pos hd).ne'
  have hh := covariance_nonneg hf hr hri
  rw [hm, one_mul] at hh
  refine hh.trans_eq ?_
  rw [student, tilted, if_neg hz, density_integral (studentKernel_meas _) (fun x => (studentKernel_pos hs x).le),
    density_integral ((tiltedKernel_meas _).div_const _) (fun x =>
      div_nonneg (tiltedKernel_nonneg ⟨hδ.le, hd⟩ x) (mass_pos hd).le)]
  simp_rw [← mul_assoc, mul_comm (studentKernel s _), hfactor]


private def baseProfile (x : ℝ) : ℝ := exp (-2 * |x|)

private lemma base_profile : Profile baseProfile := by
  refine ⟨by unfold baseProfile; fun_prop, fun _ => (exp_pos _).le, ?_, ?_⟩
  · intro x
    exact exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  · intro x y h
    exact exp_le_exp.mpr (by linarith)

private lemma smooth_dirac (f : ℝ → ℝ) : smooth (Measure.dirac 0) f = f := by
  funext x
  simp [smooth, integral_dirac]

private lemma smooth_gaussian_profile (v : ℝ≥0) {f : ℝ → ℝ} (hf : Profile f) :
    Profile (smooth (gaussianReal 0 v) f) := by
  by_cases hv : v = 0
  · simpa [hv, gaussianReal_zero_var, smooth_dirac] using hf
  · refine ⟨smooth_meas hf.meas, fun x => (smooth_bounds hf x).1, fun x => (smooth_bounds hf x).2, ?_⟩
    rw [gaussianReal_of_var_ne_zero _ hv]
    apply smooth_radial_density (measurable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _)
      (gaussianPDFReal_nonneg _ _) _ hf
    intro x y h
    simp only [gaussianPDFReal, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [sq_le_sq.mpr h]

private lemma smooth_gaussian_add (v w : ℝ≥0) {f : ℝ → ℝ} (hf : Profile f) :
    smooth (gaussianReal 0 v) (smooth (gaussianReal 0 w) f) =
      smooth (gaussianReal 0 (v + w)) f := by
  funext x
  have he : gaussianReal 0 v ∗ gaussianReal 0 w = gaussianReal 0 (v + w) := by
    simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w))
  unfold smooth
  rw [← he, Measure.conv, integral_map (f := fun y => f (x + y))
    (by fun_prop) ((hf.meas.comp (by fun_prop)).aestronglyMeasurable)]
  have hi : Integrable (fun p : ℝ × ℝ => f (x + (p.1 + p.2)))
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) :=
    integrable_bounded (hf.meas.comp (by fun_prop)) (b := 1) (fun p => by
      rw [abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)
  rw [integral_prod _ hi]
  simp only [add_assoc]

private def gaussianAverage (v : ℝ) :=
  ∫ x, exp (-2 * √v * |x|) ∂gaussianReal 0 1

private lemma gaussianAverage_bounds (v : ℝ) :
    0 ≤ gaussianAverage v ∧ gaussianAverage v ≤ 1 := by
  have hn (x : ℝ) : 0 ≤ exp (-2 * √v * |x|) := (exp_pos _).le
  have h₁ (x : ℝ) : exp (-2 * √v * |x|) ≤ 1 := by
    apply exp_le_one_iff.mpr
    nlinarith [mul_nonneg (sqrt_nonneg v) (abs_nonneg x)]
  refine ⟨integral_nonneg hn, ?_⟩
  simpa [gaussianAverage] using (integral_mono_of_nonneg (μ := gaussianReal 0 1)
    (.of_forall hn) (integrable_const (1 : ℝ)) (.of_forall h₁))

private lemma gaussianAverage_antitone : Antitone gaussianAverage := by
  intro v w h
  apply integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
  · apply integrable_bounded (by fun_prop) (b := 1)
    intro x
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sqrt_nonneg v) (abs_nonneg x)])
  · refine .of_forall fun x => exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (abs_nonneg x)]

private lemma gaussianAverage_cont : Continuous gaussianAverage := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun _ => (by fun_prop : Measurable fun x : ℝ => exp (-2 * √_ * |x|)).aestronglyMeasurable
  · intro v
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      nlinarith [mul_nonneg (sqrt_nonneg v) (abs_nonneg x)]
  · exact integrable_const _
  · exact .of_forall fun x => by fun_prop

private lemma gaussianAverage_convex : ConvexOn ℝ (Ici 0) gaussianAverage := by
  refine ⟨convex_Ici _, ?_⟩
  intro v hv w hw a b ha hb hab
  simp only [smul_eq_mul, gaussianAverage]
  have hi (v : ℝ) : Integrable (fun x => exp (-2 * √v * |x|)) (gaussianReal 0 1) := by
    apply integrable_bounded (by fun_prop) (b := 1)
    intro x
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    nlinarith [mul_nonneg (sqrt_nonneg v) (abs_nonneg x)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
  apply integral_mono (hi _) (((hi _).const_mul _).add ((hi _).const_mul _))
  intro x
  have hs := strictConcaveOn_sqrt.concaveOn.2 hv hw ha hb hab
  simp only [smul_eq_mul] at hs
  have he := convexOn_exp.2
    (mem_univ (-2 * √v * |x|)) (mem_univ (-2 * √w * |x|)) ha hb hab
  simp only [smul_eq_mul] at he
  refine (exp_le_exp.mpr ?_).trans he
  nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg x)]

private lemma gaussianRescale (v : ℝ≥0) :
    Measure.map (fun x : ℝ => x * √(v : ℝ)) (gaussianReal 0 1) = gaussianReal 0 v := by
  have he : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) = v := NNReal.eq (sq_sqrt v.2)
  simpa only [he, mul_one, mul_zero] using
    (gaussianReal_map_mul_const (μ := 0) (v := 1) (√(v : ℝ)))

private lemma gaussianAverage_eq (v : ℝ≥0) :
    smooth (gaussianReal 0 v) baseProfile 0 = gaussianAverage v := by
  unfold smooth gaussianAverage
  simp only [zero_add]
  rw [← gaussianRescale v, integral_map (f := baseProfile)
    (by fun_prop) base_profile.meas.aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [baseProfile, abs_mul, abs_of_nonneg (sqrt_nonneg (v : ℝ))]
  congr 1
  ring

private def piAverage {n : ℕ} (μ : Fin n → Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ z : Fin n → ℝ, f (x + ∑ i, z i) ∂Measure.pi μ

private lemma piAverage_zero (μ : Fin 0 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ℝ → ℝ) : piAverage μ f = f := by
  funext x
  simp [piAverage]

private lemma piAverage_succ {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : ℝ → ℝ} (hf : Profile f) :
    piAverage μ f = smooth (μ 0) (piAverage (fun i => μ i.succ) f) := by
  funext x
  unfold piAverage smooth
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rw [integral_prod]
  · simp only [add_assoc]
  · exact integrable_bounded (hf.meas.comp (by fun_prop)) (b := 1)
      (fun p => by rw [abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)

private lemma piAverage_profile {n : ℕ} (δ : Fin n → ℝ) (hd : ∀ i, |δ i| ≤ π / 4)
    {f : ℝ → ℝ} (hf : Profile f) : Profile (piAverage (fun i => tilted (δ i)) f) := by
  induction n with
  | zero =>
    let (i : Fin 0) := tilted_prob (hd i)
    rwa [piAverage_zero]
  | succ n ih =>
    let (i : Fin (n + 1)) := tilted_prob (hd i)
    rw [piAverage_succ _ hf]
    exact tilted_profile (hd 0) (ih (fun i => δ i.succ) (fun i => hd i.succ))

private lemma smooth_piAverage {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {f : ℝ → ℝ} (hf : Profile f) :
    smooth μ (piAverage ν f) = piAverage ν (smooth μ f) := by
  funext x
  unfold smooth piAverage
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => f (x + p.1 + ∑ i, p.2 i))
      (μ.prod (Measure.pi ν)) := integrable_bounded (hf.meas.comp (by fun_prop)) (b := 1)
        (fun p => by rw [abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  simp only [add_right_comm]

/-- Adding an independent centered Gaussian allows the comparison to iterate over coordinates. -/
private lemma product_comparison {n : ℕ} (δ : Fin n → ℝ) (hd : ∀ i, |δ i| ≤ π / 4)
    (v : ℝ≥0) :
    gaussianAverage ((v : ℝ) + ∑ i, δ i ^ 2) ≤
      piAverage (fun i => tilted (δ i)) (smooth (gaussianReal 0 v) baseProfile) 0 := by
  let (i : Fin n) := tilted_prob (hd i)
  induction n generalizing v with
  | zero => simpa [piAverage_zero] using le_of_eq (gaussianAverage_eq v).symm
  | succ n ih =>
    let ν (i : Fin n) := tilted (δ i.succ)
    let L := ∑ i : Fin n, δ i.succ ^ 2
    let f := piAverage ν (smooth (gaussianReal 0 v) baseProfile)
    have hf : Profile f := piAverage_profile _ (fun i => hd i.succ)
      (smooth_gaussian_profile _ base_profile)
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [piAverage_succ _ (smooth_gaussian_profile _ base_profile), Fin.sum_univ_succ]
    change gaussianAverage ((v : ℝ) + (δ 0 ^ 2 + L)) ≤ smooth (tilted (δ 0)) f 0
    by_cases hz : δ 0 = 0
    · simpa [hz, tilted, smooth_dirac, f, ν, L] using
        ih (fun i => δ i.succ) (fun i => hd i.succ) v
    let s := sin |δ 0|
    have hs : 0 < s := sin_pos_of_pos_of_lt_pi (abs_pos.mpr hz) (by linarith [hd 0, pi_pos])
    have hs₂ : s ^ 2 ≤ δ 0 ^ 2 := by
      have hh := Real.abs_sin_le_abs (x := |δ 0|)
      rw [abs_abs] at hh
      exact sq_le_sq.mpr hh
    have hc := tilted_compare (hd 0) hz hf
    simp only [smooth, zero_add]
    refine le_trans ?_ hc
    rw [student_mix hs hf]
    have hx (t : ℝ) : (∫ x, f x ∂gaussianReal 0 (variance s t)) =
        piAverage ν (smooth (gaussianReal 0 (variance s t + v)) baseProfile) 0 := by
      have H := congrFun (smooth_piAverage (gaussianReal 0 (variance s t)) ν
        (smooth_gaussian_profile v base_profile)) 0
      simpa only [smooth_gaussian_add _ _ base_profile, f, smooth, zero_add] using H
    simp_rw [hx]
    let m (t : ℝ) := (variance s t : ℝ) + (v : ℝ) + L
    have hm : Integrable m gammaMix := ((variance_mean s).1.add (integrable_const _)).add (integrable_const _)
    have hm' : (∫ t, m t ∂gammaMix) = s ^ 2 + (v : ℝ) + L := by
      have h₁ := integral_add (μ := gammaMix)
        ((variance_mean s).1.add (integrable_const (v : ℝ))) (integrable_const L)
      have h₂ := integral_add (μ := gammaMix) (variance_mean s).1 (integrable_const (v : ℝ))
      simpa only [Pi.add_apply, (variance_mean s).2, h₂, integral_const,
        probReal_univ, smul_eq_mul, one_mul] using h₁
    have hmg : Integrable (gaussianAverage ∘ m) gammaMix := integrable_bounded
      (gaussianAverage_cont.measurable.comp (((variance_real_meas s).add_const _).add_const _)) (b := 1) (fun t => by
        rw [Function.comp_apply, abs_of_nonneg (gaussianAverage_bounds _).1]
        exact (gaussianAverage_bounds _).2)
    have hj := gaussianAverage_convex.map_integral_le gaussianAverage_cont.continuousOn
      isClosed_Ici (μ := gammaMix) (f := m)
      (.of_forall fun t => show 0 ≤ m t from add_nonneg (add_nonneg (variance s t).2 v.2) hL)
      hm hmg
    rw [hm'] at hj
    refine (gaussianAverage_antitone (show s ^ 2 + (v : ℝ) + L ≤
      (v : ℝ) + (δ 0 ^ 2 + L) by linarith)).trans (hj.trans ?_)
    apply integral_mono_of_nonneg (μ := gammaMix) (f := gaussianAverage ∘ m)
      (.of_forall fun _ => (gaussianAverage_bounds _).1)
    · rw [← funext hx]
      have he (t : ℝ) : (∫ x, f x ∂gaussianReal 0 (variance s t)) =
          ∫ x, f (x * √(variance s t : ℝ)) ∂gaussianReal 0 1 := by
        rw [← gaussianRescale, integral_map (by fun_prop) hf.meas.aestronglyMeasurable]
      simp_rw [he]
      have hfun : Measurable (fun p : ℝ × ℝ => f (p.2 * √(variance s p.1 : ℝ))) :=
        hf.meas.comp (measurable_snd.mul (continuous_sqrt.measurable.comp
          ((variance_real_meas s).comp measurable_fst)))
      exact (integrable_bounded hfun (μ := gammaMix.prod (gaussianReal 0 1)) (b := 1)
        (fun p => by rw [abs_of_nonneg (hf.nonneg _)]; exact hf.le_one _)).integral_prod_left
    · exact .of_forall fun t => by
        simpa [m, ν, L] using ih (fun i => δ i.succ) (fun i => hd i.succ) (variance s t + v)


private lemma density_pi {n : ℕ} (w : Fin n → ℝ → ℝ)
    (hn : ∀ i x, 0 ≤ w i x) (hi : ∀ i, Integrable (w i))
    [∀ i, IsProbabilityMeasure (density volume (w i))] :
    Measure.pi (fun i => density volume (w i)) =
      density volume (fun x : Fin n → ℝ => ∏ i, w i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [density, withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have HP : Integrable (fun x : Fin n → ℝ => ∏ i, w i (x i)) := Integrable.fintype_prod hi
  rw [← ofReal_integral_eq_lintegral_ofReal HP.restrict
    (.of_forall fun x => Finset.prod_nonneg fun i _ => hn i (x i))]
  simp_rw [density, withDensity_apply _ (hs _),
    ← ofReal_integral_eq_lintegral_ofReal (hi _).restrict (.of_forall (hn _))]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (f := w i) (hn i))]
  congr 1
  simp_rw [← integral_indicator (hs _)]
  rw [← integral_fin_nat_prod_volume_eq_prod (fun i => (s i).indicator (w i)),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  congr 1
  funext x
  classical
  by_cases hx : x ∈ univ.pi s
  · rw [indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
      simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

private def cosinePDF (x : ℝ) : ℝ := (2 / π) * amp x ^ 2

private lemma cosinePDF_int : Integrable cosinePDF ∧ (∫ x, cosinePDF x) = 1 := by
  have he : weight 0 = cosinePDF := by funext x; simp [weight, cosinePDF, pow_two]
  simpa [he, affinity, pi_ne_zero] using (weight_int (δ := 0) ⟨le_rfl, by positivity⟩)

private def side {n : ℕ} (δ x : Fin n → ℝ) : ℝ :=
  ∏ i, cosinePDF (x i + δ i)

private lemma side_int {n : ℕ} (δ : Fin n → ℝ) :
    Integrable (side δ) ∧ (∫ x, side δ x) = 1 := by
  have hp (i : Fin n) : MeasurePreserving (fun x : ℝ => x + δ i) volume volume :=
    measurePreserving_add_right volume (δ i)
  have hi (i : Fin n) : Integrable (fun x : ℝ => cosinePDF (x + δ i)) :=
    (hp i).integrable_comp_of_integrable cosinePDF_int.1
  refine ⟨Integrable.fintype_prod hi, ?_⟩
  calc
    (∫ x, side δ x) = ∏ i : Fin n, ∫ y, cosinePDF (y + δ i) :=
      integral_fin_nat_prod_volume_eq_prod (fun (i : Fin n) (y : ℝ) => cosinePDF (y + δ i))
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have h := (hp i).integral_comp (MeasurableEquiv.addRight (δ i)).measurableEmbedding cosinePDF
      exact h.trans cosinePDF_int.2

private lemma overlap_point {n : ℕ} (δ x : Fin n → ℝ) :
    min (side δ x) (side (-δ) x) =
      (∏ i, weight (δ i) (x i)) * baseProfile (∑ i, score (δ i) (x i)) := by
  classical
  let A (i : Fin n) := amp (x i - δ i)
  let B (i : Fin n) := amp (x i + δ i)
  have ha (i : Fin n) : 0 ≤ A i := amp_nonneg _
  have hb (i : Fin n) : 0 ≤ B i := amp_nonneg _
  change min (∏ i, (2 / π) * B i ^ 2) (∏ i, (2 / π) * A i ^ 2) =
    (∏ i, (2 / π) * (A i * B i)) * baseProfile (∑ i, score (δ i) (x i))
  by_cases h : ∀ i, 0 < A i ∧ 0 < B i
  · let W := ∏ i, (2 / π) * (A i * B i)
    let T := ∑ i, score (δ i) (x i)
    have hW : 0 ≤ W := Finset.prod_nonneg fun i _ => by positivity [ha i, hb i]
    have hExp (i : Fin n) : exp (2 * score (δ i) (x i)) = A i / B i := by
      have hh : 2 * score (δ i) (x i) = log (A i) - log (B i) := by
        unfold score A B
        ring
      rw [hh, ← log_div (h i).1.ne' (h i).2.ne', exp_log (div_pos (h i).1 (h i).2)]
    have h₁ : (∏ i, (2 / π) * A i ^ 2) = W * exp (2 * T) := by
      unfold W T
      rw [Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [hExp]
      field_simp [(h i).2.ne']
    have h₂ : (∏ i, (2 / π) * B i ^ 2) = W * exp (-(2 * T)) := by
      unfold W T
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [exp_neg, hExp, inv_div]
      field_simp [(h i).1.ne']
    rw [h₁, h₂]
    change min (W * exp (-(2 * T))) (W * exp (2 * T)) = W * exp (-2 * |T|)
    by_cases hT : 0 ≤ T
    · rw [abs_of_nonneg hT, min_eq_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hW)]
      congr 2
      ring
    · rw [abs_of_neg (lt_of_not_ge hT),
        min_eq_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hW)]
      congr 2
      ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    by_cases hz : A i = 0
    · have hA : (∏ j, (2 / π) * A j ^ 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
      have hW : (∏ j, (2 / π) * (A j * B j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
      rw [hA, hW, zero_mul, min_eq_right (Finset.prod_nonneg fun j _ => by positivity)]
    · have hB : B i = 0 := le_antisymm (hi (lt_of_le_of_ne (ha i) (Ne.symm hz))) (hb i)
      have hB' : (∏ j, (2 / π) * B j ^ 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hB])
      have hW : (∏ j, (2 / π) * (A j * B j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hB])
      rw [hB', hW, zero_mul, min_eq_left (Finset.prod_nonneg fun j _ => by positivity)]

private lemma overlap_integral {n : ℕ} (δ : Fin n → ℝ) (hd : ∀ i, |δ i| ≤ π / 4) :
    (∫ x, min (side δ x) (side (-δ) x)) =
      (∏ i, mass (δ i)) * piAverage (fun i => tilted (δ i)) baseProfile 0 := by
  let w (i : Fin n) (x : ℝ) := weight (δ i) x / mass (δ i)
  let μ (i : Fin n) := density volume (w i)
  let (i : Fin n) : IsProbabilityMeasure (μ i) := normalizedWeight_prob (hd i)
  let (i : Fin n) := tilted_prob (hd i)
  have hmap := Measure.pi_map_pi (μ := μ) (f := fun i => score (δ i))
    (fun i => (score_measurable _).aemeasurable)
  simp_rw [show ∀ i, Measure.map (score (δ i)) (μ i) = tilted (δ i) from fun i => tilted_map (hd i)] at hmap
  have hf : Measurable (fun x : Fin n → ℝ => baseProfile (∑ i, x i)) :=
    base_profile.meas.comp (by fun_prop)
  have hS : Measurable (fun x : Fin n → ℝ => fun i => score (δ i) (x i)) :=
    measurable_pi_lambda _ fun i => (score_measurable _).comp (measurable_pi_apply i)
  have hm (i : Fin n) : Measurable (w i) := (weight_measurable _).div_const _
  have hn (i : Fin n) (x : ℝ) : 0 ≤ w i x :=
    div_nonneg (weight_nonneg _ _) (mass_pos (hd i)).le
  have hi (i : Fin n) : Integrable (w i) := by
    have H := (weight_int (δ := |δ i|) ⟨abs_nonneg _, hd i⟩).1
    rw [show weight |δ i| = weight (δ i) from funext (weight_abs (δ i))] at H
    exact H.div_const _
  have hw : Measurable (fun x : Fin n → ℝ => ∏ i, w i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  simp_rw [overlap_point]
  simp only [piAverage, zero_add]
  rw [← hmap, integral_map hS.aemeasurable hf.aestronglyMeasurable,
    show Measure.pi μ = density volume (fun x : Fin n → ℝ => ∏ i, w i (x i)) from density_pi w hn hi,
    density_integral hw (fun x => Finset.prod_nonneg fun i _ => hn i (x i)), ← integral_const_mul]
  congr 1
  funext x
  simp only [← mul_assoc, ← Finset.prod_mul_distrib, w]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (mass_pos (hd i)).ne']

private lemma gaussian_overlap {v : ℝ} (hv : 0 ≤ v) :
    exp (-2 * v) * gaussianAverage v =
      1 - (2 / √(2 * π)) * ∫ s in (0 : ℝ)..(2 * √v), exp (-(s ^ 2) / 2) := by
  let g (t : ℝ) := exp (-(t ^ 2) / 2)
  let b := 2 * √v
  have hb : 0 ≤ b := by positivity
  have hg (x : ℝ) : g x = exp (-(1 / 2) * x ^ 2) := by
    dsimp [g]
    congr 1
    ring
  have hG : Integrable g := by
    rw [show g = (fun x => exp (-(1 / 2) * x ^ 2)) from funext hg]
    exact integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have hz : (∫ t in Ioi (0 : ℝ), g t) = √(2 * π) / 2 := by
    simp_rw [hg, integral_gaussian_Ioi]
    congr 2
    ring
  have hhalf := setIntegral_union (s := Ioc 0 b) (t := Ioi b)
    (disjoint_left.mpr fun x hx hx' => (not_lt_of_ge hx.2) hx') measurableSet_Ioi
    hG.integrableOn hG.integrableOn
  have hu : Ioc 0 b ∪ Ioi b = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hb.trans_lt h
    · intro h
      by_cases h' : x ≤ b
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (lt_of_not_ge h')
  rw [hu, hz, ← intervalIntegral.integral_of_le hb] at hhalf
  have ht := (measurePreserving_add_right (volume : Measure ℝ) b).setIntegral_preimage_emb
    (MeasurableEquiv.addRight b).measurableEmbedding g (Ioi b)
  have ht' : (fun x : ℝ => x + b) ⁻¹' Ioi b = Ioi 0 := by ext x; simp
  rw [ht'] at ht
  have hnorm : 0 < √(2 * π) := by positivity
  calc
    exp (-2 * v) * gaussianAverage v =
        (2 / √(2 * π)) * ∫ t in Ioi (0 : ℝ), g (t + b) := by
      rw [gaussianAverage, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul]
      have he (x : ℝ) :
          exp (-2 * v) * ((√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) * exp (-2 * √v * |x|)) =
            (√(2 * π))⁻¹ * g (|x| + b) := by
        dsimp only [g]
        rw [← sq_abs x]
        calc
          _ = (√(2 * π))⁻¹ * (exp (-(|x| ^ 2) / 2) *
              (exp (-2 * v) * exp (-2 * √v * |x|))) := by ring
          _ = _ := by
            rw [← exp_add, ← exp_add]
            congr 2
            dsimp [b]
            nlinarith [sq_sqrt hv]
      simp_rw [he]
      rw [integral_const_mul, integral_comp_abs (f := fun t => g (t + b)), integral_const_mul]
      ring
    _ = 1 - (2 / √(2 * π)) * ∫ s in (0 : ℝ)..b, g s := by
      rw [ht]
      field_simp [hnorm.ne']
      linarith

private lemma centered_bound {n : ℕ} (δ : Fin n → ℝ) (hd : ∀ i, |δ i| ≤ π / 4) :
    (∫ x, |side δ x - side (-δ) x|) ≤
      (4 / √(2 * π)) * ∫ s in (0 : ℝ)..(2 * √(∑ i, δ i ^ 2)), exp (-(s ^ 2) / 2) := by
  let v := ∑ i, δ i ^ 2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : exp (-2 * v) ≤ ∏ i, mass (δ i) := by
    have h (i : Fin n) : exp (-2 * δ i ^ 2) ≤ mass (δ i) := by
      have H := affinity_ge (2 * |δ i|) ⟨by positivity, by linarith [hd i]⟩
      rw [mass, show -2 * δ i ^ 2 = -((2 * |δ i|) ^ 2) / 2 by rw [← sq_abs (δ i)]; ring]
      exact H
    simpa only [v, Finset.mul_sum, exp_sum] using Finset.prod_le_prod
      (fun i _ => (exp_pos (-2 * δ i ^ 2)).le) (fun i _ => h i)
  have he := product_comparison δ hd 0
  simp only [NNReal.coe_zero, zero_add, gaussianReal_zero_var, smooth_dirac] at he
  have hO := mul_le_mul hprod he (gaussianAverage_bounds v).1
    (Finset.prod_nonneg fun i _ => (mass_pos (hd i)).le)
  rw [← overlap_integral δ hd, gaussian_overlap hv] at hO
  have hi₁ := (side_int δ).1
  have hi₂ := (side_int (-δ)).1
  have ha :
      (∫ x, |side δ x - side (-δ) x|) = 2 - 2 * ∫ x, min (side δ x) (side (-δ) x) := by
    have hmin : Integrable (fun x => min (side δ x) (side (-δ) x)) := hi₁.inf hi₂
    have hh (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
      rcases le_total a b with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
        ring
    simp_rw [hh]
    calc
      _ = (∫ x, (side δ + side (-δ)) x) -
          (∫ x, 2 * min (side δ x) (side (-δ) x)) :=
        integral_sub (hi₁.add hi₂) (hmin.const_mul _)
      _ = _ := by
        have hsum : (∫ x, (side δ + side (-δ)) x) = (∫ x, side δ x) + ∫ x, side (-δ) x :=
          integral_add hi₁ hi₂
        rw [hsum, integral_const_mul, (side_int δ).2, (side_int (-δ)).2]
        ring
  rw [ha]
  change 2 - 2 * (∫ x, min (side δ x) (side (-δ) x)) ≤
    (4 / √(2 * π)) * ∫ s in (0 : ℝ)..(2 * √v), exp (-(s ^ 2) / 2)
  ring_nf at hO ⊢
  linarith only [hO]

end
end KomlosGaussianComparison

open KomlosGaussianComparison in
theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H2 := by
  intro C hC n h hh
  let k := π / (2 * C)
  have hk : 0 < k := by positivity
  let δ : Fin n → ℝ := fun i => k * h i / 2
  have hd (i : Fin n) : |δ i| ≤ π / 4 := by
    change |k * h i / 2| ≤ π / 4
    rw [abs_div, abs_mul, abs_of_pos hk]
    norm_num
    calc
      k * |h i| / 2 ≤ k * C / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh i) hk.le) (by norm_num)
      _ = π / 4 := by
        dsimp [k]
        field_simp
        norm_num
  have hsq : 2 * √(∑ i, δ i ^ 2) = π * √(∑ i, h i ^ 2) / (2 * C) := by
    have he : (∑ i, δ i ^ 2) = (k / 2) ^ 2 * ∑ i, h i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [δ]
      ring
    rw [he, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    dsimp [k]
    ring
  let F (x : Fin n → ℝ) := |side δ x - side (-δ) x|
  have hCk : k * (2 / π) = 1 / C := by dsimp [k]; field_simp [pi_ne_zero]
  have hdat (t : ℝ) : (if |t| < C then cos (π * t / (2 * C)) ^ 2 / C else 0) =
      k * cosinePDF (k * t) := by
    have ht : |t| < C ↔ |k * t| < π / 2 := by
      have hc : k * C = π / 2 := by dsimp [k]; field_simp
      rw [abs_mul, abs_of_pos hk, ← hc]
      exact (mul_lt_mul_iff_right₀ hk).symm
    by_cases hb : |t| < C
    · have harg : π * t / (2 * C) = k * t := by
        dsimp [k]
        ring
      rw [if_pos hb, cosinePDF, amp, if_pos (ht.mp hb), ← mul_assoc, hCk, harg]
      ring
    · have hn : ¬ |k * t| < π / 2 := fun h => hb (ht.mpr h)
      rw [if_neg hb, cosinePDF, amp, if_neg hn]
      ring
  have hs₁ (x : Fin n → ℝ) : (∏ i, if |x i| < C then cos (π * x i / (2 * C)) ^ 2 / C else 0) =
      k ^ n * side δ (k • x - δ) := by
    simp_rw [hdat, Finset.prod_mul_distrib]
    simp [side]
  have hs₂ (x : Fin n → ℝ) :
      (∏ i, if |(x - h) i| < C then cos (π * (x-h) i / (2 * C)) ^ 2 / C else 0) =
        k ^ n * side (-δ) (k • x - δ) := by
    simp_rw [hdat, Finset.prod_mul_distrib]
    simp only [side, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    unfold δ
    ring
  have hrewrite (x : Fin n → ℝ) :
      |(∏ i, if |x i| < C then cos (π * x i / (2 * C)) ^ 2 / C else 0) -
        (∏ i, if |(x - h) i| < C then cos (π * (x-h) i / (2 * C)) ^ 2 / C else 0)| =
        k ^ n * F (k • x - δ) := by
    rw [hs₁, hs₂, ← mul_sub, abs_mul, abs_of_pos (pow_pos hk n)]
  simp_rw [hrewrite]
  change (∫ x : Fin n → ℝ, k ^ n * F (k • x - δ)) ≤ _
  rw [integral_const_mul]
  have hscale := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin n → ℝ)) (fun x => F (x - δ)) k (hR := hk.le)
  rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hk.ne'), one_mul]
  have htrans : (∫ x, F (x - δ)) = ∫ x, F x := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-δ)).integral_comp
        (MeasurableEquiv.addRight (-δ)).measurableEmbedding F
  rw [htrans, ← hsq]
  exact centered_bound δ hd
