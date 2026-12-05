import OMAStatements.S_mo_403395
import Mathlib

open Real MeasureTheory Set Filter Topology
open scoped Interval

namespace MO403395

private noncomputable def g (x : ℝ) : ℝ :=
  Real.log (1 - Real.sin x) / Real.sin x

private noncomputable def H (x y : ℝ) : ℝ :=
  Real.cos y / (1 - Real.sin x * Real.sin y)

private noncomputable def G (x y : ℝ) : ℝ :=
  2 * Real.arctan (Real.sin ((x - y) / 2) / Real.cos ((x + y) / 2))

private lemma one_sub_sin_mul_sin (x y : ℝ) :
    1 - Real.sin x * Real.sin y =
      Real.cos ((x + y) / 2) ^ 2 + Real.sin ((x - y) / 2) ^ 2 := by
  have hsin_x : Real.sin x = Real.sin ((x + y) / 2 + (x - y) / 2) := by ring_nf
  have hsin_y : Real.sin y = Real.sin ((x + y) / 2 - (x - y) / 2) := by ring_nf
  have h1 : Real.sin ((x + y) / 2) ^ 2 = 1 - Real.cos ((x + y) / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((x + y) / 2)]
  have h2 : Real.cos ((x - y) / 2) ^ 2 = 1 - Real.sin ((x - y) / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]
  rw [hsin_x, hsin_y, Real.sin_add, Real.sin_sub]
  calc
    1 - (Real.sin ((x + y) / 2) * Real.cos ((x - y) / 2) +
          Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2)) *
        (Real.sin ((x + y) / 2) * Real.cos ((x - y) / 2) -
          Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2))
      = 1 - Real.sin ((x + y) / 2) ^ 2 * Real.cos ((x - y) / 2) ^ 2 +
          Real.cos ((x + y) / 2) ^ 2 * Real.sin ((x - y) / 2) ^ 2 := by ring
    _ = 1 - (1 - Real.cos ((x + y) / 2) ^ 2) * (1 - Real.sin ((x - y) / 2) ^ 2) +
          Real.cos ((x + y) / 2) ^ 2 * Real.sin ((x - y) / 2) ^ 2 := by rw [h1, h2]
    _ = Real.cos ((x + y) / 2) ^ 2 + Real.sin ((x - y) / 2) ^ 2 := by ring

private lemma cos_eq_add_trig (x y : ℝ) :
    Real.cos ((x - y) / 2) * Real.cos ((x + y) / 2) +
      Real.sin ((x - y) / 2) * Real.sin ((x + y) / 2) = Real.cos y := by
  have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
  conv_rhs => rw [hy]
  rw [Real.cos_sub]
  ring

private lemma cos_half_add_pos {x y : ℝ} (h0 : 0 < x + y) (hpi : x + y < Real.pi) :
    0 < Real.cos ((x + y) / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

private lemma denom_pos {x y : ℝ} (h0 : 0 < x + y) (hpi : x + y < Real.pi) :
    0 < 1 - Real.sin x * Real.sin y := by
  rw [one_sub_sin_mul_sin]
  have hc : 0 < Real.cos ((x + y) / 2) := cos_half_add_pos h0 hpi
  positivity

private lemma hasDerivAt_G_x {x y : ℝ} (h0 : 0 < x + y) (hpi : x + y < Real.pi) :
    HasDerivAt (fun t => G t y) (H x y) x := by
  have hc : Real.cos ((x + y) / 2) ≠ 0 := (cos_half_add_pos h0 hpi).ne'
  have hden : 1 - Real.sin x * Real.sin y ≠ 0 := (denom_pos h0 hpi).ne'
  have h1 : HasDerivAt (fun t => (t - y) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).sub_const y).div_const 2
  have h2 : HasDerivAt (fun t => (t + y) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).add_const y).div_const 2
  have hsin : HasDerivAt (fun t => Real.sin ((t - y) / 2))
      (Real.cos ((x - y) / 2) * (1 / 2)) x := h1.sin
  have hcos : HasDerivAt (fun t => Real.cos ((t + y) / 2))
      (-Real.sin ((x + y) / 2) * (1 / 2)) x := h2.cos
  have hdiv : HasDerivAt (fun t => Real.sin ((t - y) / 2) / Real.cos ((t + y) / 2))
      ((Real.cos ((x - y) / 2) * (1 / 2) * Real.cos ((x + y) / 2) -
        Real.sin ((x - y) / 2) * (-Real.sin ((x + y) / 2) * (1 / 2))) /
        Real.cos ((x + y) / 2) ^ 2) x := hsin.div hcos hc
  have harc := hdiv.arctan
  have hmul := harc.const_mul 2
  refine hmul.congr_deriv ?_
  unfold H
  have hsum := one_sub_sin_mul_sin x y
  have hnum := cos_eq_add_trig x y
  have hsq_pos : Real.cos ((x + y) / 2) ^ 2 + Real.sin ((x - y) / 2) ^ 2 ≠ 0 := by
    rw [← hsum]; exact hden
  field_simp [hc, hden, hsq_pos]
  rw [← hsum, ← hnum]
  ring

private lemma G_zero {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) : G 0 y = -y := by
  unfold G
  have harg : Real.sin ((0 - y) / 2) / Real.cos ((0 + y) / 2) = Real.tan (-(y / 2)) := by
    rw [show (0 - y) / 2 = -(y / 2) by ring, show (0 + y) / 2 = y / 2 by ring]
    rw [Real.tan_eq_sin_div_cos, Real.cos_neg]
  rw [harg, Real.arctan_tan (by linarith [hy.1, hy.2, Real.pi_pos]) (by linarith [hy.1, hy.2, Real.pi_pos])]
  ring

private lemma G_pi_div_two {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    G (Real.pi / 2) y = Real.pi / 2 := by
  unfold G
  have hc : Real.cos ((Real.pi / 2 + y) / 2) ≠ 0 :=
    (cos_half_add_pos (by linarith [hy.1, Real.pi_pos]) (by linarith [hy.2])).ne'
  have hsin : Real.sin ((Real.pi / 2 - y) / 2) = Real.cos ((Real.pi / 2 + y) / 2) := by
    rw [show (Real.pi / 2 - y) / 2 = Real.pi / 2 - (Real.pi / 2 + y) / 2 by ring]
    exact Real.sin_pi_div_two_sub _
  rw [hsin, div_self hc, Real.arctan_one]
  ring

private lemma G_antisymm (x y : ℝ) : G y x = -G x y := by
  unfold G
  rw [show (y - x) / 2 = -((x - y) / 2) by ring, show (y + x) / 2 = (x + y) / 2 by ring]
  rw [Real.sin_neg, neg_div, Real.arctan_neg]
  ring

private lemma continuousOn_H_x {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    ContinuousOn (fun x => H x y) (Icc 0 (Real.pi / 2)) := by
  unfold H
  refine continuousOn_const.div ?_ ?_
  · fun_prop
  · intro x hx
    exact (denom_pos (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])).ne'

private lemma integral_H_x {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), H x y) = Real.pi / 2 + y := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt (fun t => G t y) (H x y) x := by
    intro x hx
    rw [uIcc_of_le hpi] at hx
    exact hasDerivAt_G_x (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have hint : IntervalIntegrable (fun x => H x y) volume 0 (Real.pi / 2) :=
    (continuousOn_H_x hy).intervalIntegrable_of_Icc hpi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, G_pi_div_two hy, G_zero hy]
  ring

private lemma integral_mul_H_x {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), x * H x y) =
      Real.pi ^ 2 / 4 - ∫ x in (0 : ℝ)..(Real.pi / 2), G x y := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hu : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt (fun t : ℝ => t) 1 x :=
    fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt (fun t => G t y) (H x y) x := by
    intro x hx
    rw [uIcc_of_le hpi] at hx
    exact hasDerivAt_G_x (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have hu' : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable (fun x => H x y) volume 0 (Real.pi / 2) :=
    (continuousOn_H_x hy).intervalIntegrable_of_Icc hpi
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [one_mul, zero_mul, sub_zero] at hparts
  rw [hparts, G_pi_div_two hy]
  ring

private lemma hasDerivAt_log_y {x y : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hy : y ∈ Icc 0 (Real.pi / 2)) :
    HasDerivAt (fun t => -Real.log (1 - Real.sin x * Real.sin t) / Real.sin x) (H x y) y := by
  have hsinx : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
  have hden : 1 - Real.sin x * Real.sin y ≠ 0 :=
    (denom_pos (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])).ne'
  have h1 : HasDerivAt (fun t => 1 - Real.sin x * Real.sin t) (-(Real.sin x * Real.cos y)) y :=
    ((Real.hasDerivAt_sin y).const_mul (Real.sin x)).const_sub 1
  have h2 := h1.log hden
  have h3 := (h2.neg).div_const (Real.sin x)
  refine h3.congr_deriv ?_
  unfold H
  field_simp [hsinx, hden]

private lemma continuousOn_H_y {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ContinuousOn (fun y => H x y) (Icc 0 (Real.pi / 2)) := by
  unfold H
  refine continuousOn_cos.div ?_ ?_
  · fun_prop
  · intro y hy
    exact (denom_pos (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])).ne'

private lemma integral_H_y {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    (∫ y in (0 : ℝ)..(Real.pi / 2), H x y) = -g x := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => -Real.log (1 - Real.sin x * Real.sin t) / Real.sin x) (H x y) y := by
    intro y hy
    rw [uIcc_of_le hpi] at hy
    exact hasDerivAt_log_y hx hy
  have hint : IntervalIntegrable (fun y => H x y) volume 0 (Real.pi / 2) :=
    (continuousOn_H_y hx).intervalIntegrable_of_Icc hpi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold g
  simp [Real.sin_pi_div_two, Real.sin_zero, neg_div]

private lemma integral_mul_H_y {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    (∫ y in (0 : ℝ)..(Real.pi / 2), x * H x y) = -OMA.S_mo_403395.f x := by
  rw [intervalIntegral.integral_const_mul, integral_H_y hx]
  unfold g OMA.S_mo_403395.f
  ring

private noncomputable def μ : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))

private instance : IsFiniteMeasure μ := by
  unfold μ
  exact ⟨by simp [Real.volume_Ioo]⟩

private lemma ae_mem_Ioo : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
  ae_restrict_mem measurableSet_Ioo

private lemma ae_mem_Ioo_prod :
    ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ p.2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr ?_
  filter_upwards [ae_mem_Ioo] with x hx
  filter_upwards [ae_mem_Ioo] with y hy
  exact ⟨hx, hy⟩

private lemma integral_eq_intervalIntegral (φ : ℝ → ℝ) :
    (∫ x, φ x ∂μ) = ∫ x in (0 : ℝ)..(Real.pi / 2), φ x := by
  unfold μ
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma measurable_H : Measurable (Function.uncurry H) := by
  show Measurable (fun p : ℝ × ℝ => H p.1 p.2)
  unfold H
  fun_prop

private lemma measurable_G : Measurable (Function.uncurry G) := by
  show Measurable (fun p : ℝ × ℝ => G p.1 p.2)
  unfold G
  fun_prop

private lemma H_nonneg_of_mem {x y : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hy : y ∈ Ioo 0 (Real.pi / 2)) : 0 ≤ H x y := by
  unfold H
  have hc : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hden : 0 < 1 - Real.sin x * Real.sin y :=
    denom_pos (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  exact div_nonneg hc.le hden.le

private lemma integrable_H_prod : Integrable (Function.uncurry H) (μ.prod μ) := by
  refine ⟨measurable_H.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hnonneg : ∀ᵐ p ∂(μ.prod μ), 0 ≤ Function.uncurry H p := by
    filter_upwards [ae_mem_Ioo_prod] with p hp
    exact H_nonneg_of_mem hp.1 hp.2
  have heq : (∫⁻ p, ‖Function.uncurry H p‖ₑ ∂(μ.prod μ)) =
      ∫⁻ p, ENNReal.ofReal (Function.uncurry H p) ∂(μ.prod μ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hnonneg] with p hp
    exact Real.enorm_eq_ofReal hp
  rw [heq, MeasureTheory.lintegral_prod_symm _ measurable_H.ennreal_ofReal.aemeasurable]
  have hinner : ∀ᵐ y ∂μ, (∫⁻ x, ENNReal.ofReal (H x y) ∂μ) ≤ ENNReal.ofReal Real.pi := by
    filter_upwards [ae_mem_Ioo] with y hy
    have hint : Integrable (fun x => H x y) μ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        ((continuousOn_H_x hy).intervalIntegrable_of_Icc (by positivity))
    have hnn : 0 ≤ᵐ[μ] (fun x => H x y) := by
      filter_upwards [ae_mem_Ioo] with x hx
      exact H_nonneg_of_mem hx hy
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_eq_intervalIntegral, integral_H_x hy]
    exact ENNReal.ofReal_le_ofReal (by linarith [hy.2])
  calc
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (H x y) ∂μ ∂μ)
      ≤ ∫⁻ _y, ENNReal.ofReal Real.pi ∂μ := lintegral_mono_ae hinner
    _ = ENNReal.ofReal Real.pi * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

private lemma integrable_g_and_integral :
    IntervalIntegrable g volume 0 (Real.pi / 2) ∧
      (∫ x in (0 : ℝ)..(Real.pi / 2), g x) = -(3 * Real.pi ^ 2 / 8) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hleft : Integrable (fun x => ∫ y, H x y ∂μ) μ :=
    integrable_H_prod.integral_prod_left
  have hae_x : (fun x => ∫ y, H x y ∂μ) =ᵐ[μ] (fun x => -g x) := by
    filter_upwards [ae_mem_Ioo] with x hx
    rw [integral_eq_intervalIntegral, integral_H_y hx]
  have hint_neg_g : Integrable (fun x => -g x) μ := hleft.congr hae_x
  have hint_g : IntervalIntegrable g volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi]
    have h : Integrable g μ := by simpa using hint_neg_g.neg
    exact h
  have hswap := MeasureTheory.integral_integral_swap integrable_H_prod
  have hlhs : (∫ x, (∫ y, H x y ∂μ) ∂μ) = -(∫ x in (0 : ℝ)..(Real.pi / 2), g x) := by
    rw [integral_congr_ae hae_x, integral_neg, integral_eq_intervalIntegral]
  have hae_y : (fun y => ∫ x, H x y ∂μ) =ᵐ[μ] (fun y => Real.pi / 2 + y) := by
    filter_upwards [ae_mem_Ioo] with y hy
    rw [integral_eq_intervalIntegral, integral_H_x hy]
  have hrhs : (∫ y, (∫ x, H x y ∂μ) ∂μ) = 3 * Real.pi ^ 2 / 8 := by
    rw [integral_congr_ae hae_y, integral_eq_intervalIntegral]
    have h1 : (∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 + y)) =
        (∫ _y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 : ℝ)) +
          ∫ y in (0 : ℝ)..(Real.pi / 2), y :=
      intervalIntegral.integral_add intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  refine ⟨hint_g, ?_⟩
  linarith [hswap, hlhs, hrhs]

private lemma integrable_mul_H_prod :
    Integrable (Function.uncurry fun x y => x * H x y) (μ.prod μ) := by
  refine (integrable_H_prod.const_mul (Real.pi / 2)).mono'
    ((measurable_fst.mul measurable_H).aestronglyMeasurable) ?_
  filter_upwards [ae_mem_Ioo_prod] with p hp
  have hH : 0 ≤ H p.1 p.2 := H_nonneg_of_mem hp.1 hp.2
  show ‖p.1 * H p.1 p.2‖ ≤ Real.pi / 2 * H p.1 p.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1.1.le hH)]
  exact mul_le_mul_of_nonneg_right hp.1.2.le hH

private lemma integrable_G_prod : Integrable (Function.uncurry G) (μ.prod μ) := by
  refine (integrable_const Real.pi).mono' measurable_G.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  show ‖G p.1 p.2‖ ≤ Real.pi
  unfold G
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have harc : |Real.arctan (Real.sin ((p.1 - p.2) / 2) / Real.cos ((p.1 + p.2) / 2))| ≤ Real.pi / 2 := by
    rw [abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  linarith

private lemma double_integral_G_eq_zero :
    (∫ y, (∫ x, G x y ∂μ) ∂μ) = 0 := by
  have hswap := MeasureTheory.integral_integral_swap integrable_G_prod
  have hanti : (∫ x, (∫ y, G x y ∂μ) ∂μ) = -(∫ y, (∫ x, G x y ∂μ) ∂μ) := by
    calc
      (∫ x, (∫ y, G x y ∂μ) ∂μ)
        = ∫ x, (∫ y, -G y x ∂μ) ∂μ := by
          simp_rw [← G_antisymm]
      _ = -(∫ x, (∫ y, G y x ∂μ) ∂μ) := by
          simp_rw [integral_neg]
  linarith

private lemma integrable_f_and_integral :
    IntervalIntegrable OMA.S_mo_403395.f volume 0 (Real.pi / 2) ∧
      (∫ x in (0 : ℝ)..(Real.pi / 2), OMA.S_mo_403395.f x) = -(Real.pi ^ 3 / 8) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hleft : Integrable (fun x => ∫ y, x * H x y ∂μ) μ :=
    integrable_mul_H_prod.integral_prod_left
  have hae_x : (fun x => ∫ y, x * H x y ∂μ) =ᵐ[μ] (fun x => -OMA.S_mo_403395.f x) := by
    filter_upwards [ae_mem_Ioo] with x hx
    rw [integral_eq_intervalIntegral, integral_mul_H_y hx]
  have hint_neg_f : Integrable (fun x => -OMA.S_mo_403395.f x) μ := hleft.congr hae_x
  have hint_f : IntervalIntegrable OMA.S_mo_403395.f volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi]
    have h : Integrable OMA.S_mo_403395.f μ := by simpa using hint_neg_f.neg
    exact h
  have hswap := MeasureTheory.integral_integral_swap integrable_mul_H_prod
  have hlhs : (∫ x, (∫ y, x * H x y ∂μ) ∂μ) =
      -(∫ x in (0 : ℝ)..(Real.pi / 2), OMA.S_mo_403395.f x) := by
    rw [integral_congr_ae hae_x, integral_neg, integral_eq_intervalIntegral]
  have hae_y : (fun y => ∫ x, x * H x y ∂μ) =ᵐ[μ]
      (fun y => Real.pi ^ 2 / 4 - ∫ x, G x y ∂μ) := by
    filter_upwards [ae_mem_Ioo] with y hy
    rw [integral_eq_intervalIntegral, integral_mul_H_x hy, integral_eq_intervalIntegral]
  have hG_int : Integrable (fun y => ∫ x, G x y ∂μ) μ :=
    integrable_G_prod.integral_prod_right
  have hrhs : (∫ y, (∫ x, x * H x y ∂μ) ∂μ) = Real.pi ^ 3 / 8 := by
    rw [integral_congr_ae hae_y, integral_sub (integrable_const _) hG_int,
      double_integral_G_eq_zero, sub_zero, integral_eq_intervalIntegral,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hint_f, ?_⟩
  linarith [hswap, hlhs, hrhs]

private lemma f_pi_sub (t : ℝ) :
    OMA.S_mo_403395.f (Real.pi - t) = Real.pi * g t - OMA.S_mo_403395.f t := by
  unfold OMA.S_mo_403395.f g
  rw [Real.sin_pi_sub]
  ring

end MO403395

theorem OMA.solution : type_of% @OMA.S_mo_403395.main := by
  have ⟨hg_int, hg_val⟩ := MO403395.integrable_g_and_integral
  have ⟨hf_int, hf_val⟩ := MO403395.integrable_f_and_integral
  have hf_sub_int : IntervalIntegrable (fun t => OMA.S_mo_403395.f (Real.pi - t))
      volume 0 (Real.pi / 2) := by
    have hfun : (fun t => OMA.S_mo_403395.f (Real.pi - t)) =
        (fun t => Real.pi * MO403395.g t - OMA.S_mo_403395.f t) :=
      funext MO403395.f_pi_sub
    rw [hfun]
    exact (hg_int.const_mul Real.pi).sub hf_int
  have hf_int_right : IntervalIntegrable OMA.S_mo_403395.f volume (Real.pi / 2) Real.pi := by
    have h := hf_sub_int.comp_sub_left Real.pi
    simpa [sub_sub_cancel, show Real.pi - 0 = Real.pi by ring,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using h.symm
  have hright : (∫ x in (Real.pi / 2)..Real.pi, OMA.S_mo_403395.f x) = -(Real.pi ^ 3 / 4) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := OMA.S_mo_403395.f)
      (a := 0) (b := Real.pi / 2) Real.pi
    rw [show Real.pi - 0 = Real.pi by ring, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp]
    simp_rw [MO403395.f_pi_sub]
    rw [intervalIntegral.integral_sub (hg_int.const_mul Real.pi) hf_int,
      intervalIntegral.integral_const_mul, hg_val, hf_val]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int hf_int_right, hf_val, hright]
  ring
