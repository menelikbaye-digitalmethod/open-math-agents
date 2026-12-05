import OMAStatements.S_mo_471273

-- Disproof of MathOverflow 471273 (injectivity of convolution operator T : L^2(μ) → L^2(ν))
-- Counterexample:
--   p(x) = ν(x) = 1_{x > 0} exp(-x)  (Exp(1) density, infinitely divisible via Gamma(1/n, 1))
--   μ(x) = (1/2) exp(-|x|)          (Laplace(0,1) = p * p^- density, infinitely divisible)
--   f(x) = 1_{-1 < x < 0} exp(-x) sin(2πx) ≠ 0 in L^2(μ), yet (f * p)(y) = 0 for all y > 0.

namespace OMA.P471273

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def pExp (x : ℝ) : ℝ := if 0 < x then Real.exp (-x) else 0

noncomputable def μLap (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-|x|)

noncomputable def fTest (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 0 then Real.exp (-x) * Real.sin (2 * Real.pi * x) else 0

noncomputable def gammaPDF (a : ℝ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (a - 1) * Real.exp (-x) / Real.Gamma a else 0

lemma pExp_nonneg (x : ℝ) : 0 ≤ pExp x := by
  unfold pExp; split_ifs <;> positivity

lemma μLap_nonneg (x : ℝ) : 0 ≤ μLap x := by
  unfold μLap; positivity

lemma measurable_pExp : Measurable pExp :=
  Measurable.ite measurableSet_Ioi (Real.continuous_exp.measurable.comp measurable_neg) measurable_const

lemma measurable_μLap : Measurable μLap :=
  (Real.continuous_exp.measurable.comp (continuous_abs.measurable.neg)).const_mul _

lemma measurable_gammaPDF (a : ℝ) : Measurable (gammaPDF a) := by
  unfold gammaPDF
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_neg)).div_const _

lemma gammaPDF_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ gammaPDF a x := by
  unfold gammaPDF
  split_ifs with hx
  · have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    positivity
  · exact le_rfl

lemma gammaPDF_one_eq_pExp : gammaPDF 1 = pExp := by
  ext x
  unfold gammaPDF pExp
  simp [Real.Gamma_one]

lemma gammaPDF_integrable {a : ℝ} (ha : 0 < a) : Integrable (gammaPDF a) volume := by
  have hc := Complex.GammaIntegral_convergent (s := (a : ℂ)) (by simpa using ha)
  have hnorm : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi 0) volume := by
    refine hc.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [Complex.norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      exact le_rfl
  have h1 : IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-x) / Real.Gamma a) (Set.Ioi 0) volume :=
    (hnorm.congr_fun (fun x _ => by ring) measurableSet_Ioi).div_const _
  rw [← integrable_indicator_iff measurableSet_Ioi] at h1
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [gammaPDF, Set.indicator_apply]

lemma gammaPDF_integral {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, gammaPDF a x = 1 := by
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have heq : ∫ x : ℝ, gammaPDF a x = ∫ x in Set.Ioi 0, x ^ (a - 1) * Real.exp (-x) / Real.Gamma a := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [gammaPDF, Set.indicator_apply]
  rw [heq, integral_div]
  have heq2 : (∫ x in Set.Ioi 0, x ^ (a - 1) * Real.exp (-x)) =
      ∫ x in Set.Ioi 0, Real.exp (-x) * x ^ (a - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => mul_comm _ _
  rw [heq2, ← Real.Gamma_eq_integral ha, div_self hG]

lemma gammaPDF_isPDF {a : ℝ} (ha : 0 < a) : OMA.S_mo_471273.IsPDF (gammaPDF a) :=
  ⟨measurable_gammaPDF a, gammaPDF_nonneg ha, gammaPDF_integral ha⟩

lemma pExp_isPDF : OMA.S_mo_471273.IsPDF pExp := by
  rw [← gammaPDF_one_eq_pExp]
  exact gammaPDF_isPDF zero_lt_one

lemma pExp_integrable : Integrable pExp volume := by
  rw [← gammaPDF_one_eq_pExp]
  exact gammaPDF_integrable zero_lt_one

lemma μLap_eq_half_sum {x : ℝ} (hx : x ≠ 0) :
    μLap x = (1 / 2 : ℝ) * (pExp x + pExp (-x)) := by
  unfold μLap pExp
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hneg : 0 < -x := by linarith
    rw [if_neg (not_lt.2 hlt.le), if_pos hneg, abs_of_neg hlt, neg_neg, zero_add]
  · have hneg : ¬ (0 < -x) := by linarith
    rw [if_pos hgt, if_neg hneg, abs_of_pos hgt, add_zero]

lemma μLap_integrable : Integrable μLap volume := by
  have hp_neg : Integrable (fun x : ℝ => pExp (-x)) volume :=
    ((Measure.measurePreserving_neg volume).integrable_comp pExp_integrable.aestronglyMeasurable).2
      pExp_integrable
  have hsum : Integrable (fun x : ℝ => (1 / 2 : ℝ) * (pExp x + pExp (-x))) volume :=
    (pExp_integrable.add hp_neg).const_mul _
  refine hsum.congr ?_
  rw [eventuallyEq_iff_exists_mem]
  refine ⟨{0}ᶜ, mem_ae_iff.2 (by simp), fun x hx => (μLap_eq_half_sum hx).symm⟩

lemma μLap_isPDF : OMA.S_mo_471273.IsPDF μLap := by
  refine ⟨measurable_μLap, μLap_nonneg, ?_⟩
  have hcongr : μLap =ᵐ[volume] fun x : ℝ => (1 / 2 : ℝ) * (pExp x + pExp (-x)) := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{0}ᶜ, mem_ae_iff.2 (by simp), fun x hx => μLap_eq_half_sum hx⟩
  have hp_neg : Integrable (fun x : ℝ => pExp (-x)) volume :=
    ((Measure.measurePreserving_neg volume).integrable_comp pExp_integrable.aestronglyMeasurable).2
      pExp_integrable
  rw [integral_congr_ae hcongr, integral_const_mul, integral_add pExp_integrable hp_neg,
    integral_neg_eq_self pExp volume, pExp_isPDF.2.2]
  norm_num

lemma exp_neg_two_mul_integral (a : ℝ) :
    ∫ y in Set.Ioi a, Real.exp (-2 * y) = (1 / 2 : ℝ) * Real.exp (-2 * a) := by
  let g : ℝ → ℝ := fun y => -(1 / 2 : ℝ) * Real.exp (-2 * y)
  have hg_cont : ContinuousWithinAt g (Set.Ici a) a :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).continuousWithinAt
  have hg_deriv : ∀ y ∈ Set.Ioi a, HasDerivAt g (Real.exp (-2 * y)) y := fun y _ => by
    have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
    have h2 := h1.exp.const_mul (-(1 / 2 : ℝ))
    rw [show -(1 / 2 : ℝ) * (Real.exp (-2 * y) * -2) = Real.exp (-2 * y) from by ring] at h2
    exact h2
  have hg_nonneg : ∀ y ∈ Set.Ioi a, 0 ≤ Real.exp (-2 * y) := fun _ _ => (Real.exp_pos _).le
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hlin : Tendsto (fun y : ℝ => -2 * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have hexp : Tendsto (fun y : ℝ => Real.exp (-2 * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [g] using hexp.const_mul (-(1 / 2 : ℝ))
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nonneg hg_tend
  simpa [g] using hint

lemma μLap_eq_conv (x : ℝ) : ∫ y : ℝ, pExp (y - x) * pExp y = μLap x := by
  let a : ℝ := max x 0
  have hfun : (fun y : ℝ => pExp (y - x) * pExp y) =
      Set.indicator (Set.Ioi a) (fun y : ℝ => Real.exp x * Real.exp (-2 * y)) := by
    ext y
    simp only [pExp, Set.indicator_apply, Set.mem_Ioi, a, max_lt_iff]
    by_cases hyx : x < y
    · have hyx' : 0 < y - x := sub_pos.2 hyx
      by_cases hy : 0 < y
      · simp only [hyx', ↓reduceIte, hy, hyx, and_self]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      · simp [hyx', hy]
    · have hyx' : ¬ (0 < y - x) := by linarith
      simp [hyx', hyx]
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul, exp_neg_two_mul_integral a]
  unfold μLap
  have hexp_eq : Real.exp x * ((1 / 2 : ℝ) * Real.exp (-2 * a)) =
      (1 / 2 : ℝ) * Real.exp (-|x|) := by
    have hpow : x + (-2 * a) = -|x| := by
      rcases le_total x 0 with hx | hx
      · simp [a, hx, abs_of_nonpos hx]
      · simp [a, hx, abs_of_nonneg hx]; ring
    calc
      Real.exp x * ((1 / 2 : ℝ) * Real.exp (-2 * a))
        = (1 / 2 : ℝ) * (Real.exp x * Real.exp (-2 * a)) := by ring
      _ = (1 / 2 : ℝ) * Real.exp (x + (-2 * a)) := by rw [← Real.exp_add]
      _ = (1 / 2 : ℝ) * Real.exp (-|x|) := by rw [hpow]
  exact hexp_eq

lemma fourierTransform_pExp_val (ξ : ℝ) :
    OMA.S_mo_471273.fourierTransform pExp ξ = (1 + Complex.I * (ξ : ℂ))⁻¹ := by
  have hint : OMA.S_mo_471273.fourierTransform pExp ξ =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (x : ℂ)) := by
    unfold OMA.S_mo_471273.fourierTransform
    have hfun' : (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp x : ℂ)) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun x : ℝ => Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (x : ℂ))) := by
      ext x
      simp only [pExp, Set.indicator_apply, Set.mem_Ioi]
      split_ifs with hx
      · simp only [Complex.ofReal_exp, Complex.ofReal_neg]
        rw [← Complex.exp_add]
        congr 1; ring
      · simp
    rw [hfun', integral_indicator measurableSet_Ioi]
  rw [hint, integral_exp_mul_complex_Ioi (by simp) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div, neg_inv, neg_neg]

lemma fourierTransform_pExp_ne_zero (ξ : ℝ) :
    OMA.S_mo_471273.fourierTransform pExp ξ ≠ 0 := by
  rw [fourierTransform_pExp_val]
  have hden : (1 + Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    simp at h1
  exact inv_ne_zero hden

lemma fourierTransform_μLap_ne_zero (ξ : ℝ) :
    OMA.S_mo_471273.fourierTransform μLap ξ ≠ 0 := by
  have hp_int : Integrable (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp x : ℂ))
      volume := by
    refine pExp_integrable.ofReal.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp measurable_pExp)).aestronglyMeasurable
    · filter_upwards with x
      have hnorm1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
        have : (-Complex.I * (ξ : ℂ) * (x : ℂ)) = ((-ξ * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pExp_nonneg x)]
      exact le_rfl
  have hp_neg_int : Integrable
      (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp (-x) : ℂ)) volume := by
    have hpn : Integrable (fun x : ℝ => pExp (-x)) volume :=
      ((Measure.measurePreserving_neg volume).integrable_comp pExp_integrable.aestronglyMeasurable).2
        pExp_integrable
    refine hpn.ofReal.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_pExp.comp measurable_neg))).aestronglyMeasurable
    · filter_upwards with x
      have h1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
        have : -Complex.I * (ξ : ℂ) * (x : ℂ) = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pExp_nonneg (-x))]
      exact le_rfl
  have hft_neg : (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp (-x) : ℂ)) =
      OMA.S_mo_471273.fourierTransform pExp (-ξ) := by
    rw [← integral_neg_eq_self (fun x : ℝ =>
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp (-x) : ℂ)) volume]
    unfold OMA.S_mo_471273.fourierTransform
    congr 1; ext x
    simp only [neg_neg, Complex.ofReal_neg]
    ring_nf
  have hcongr : (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (μLap x : ℂ)) =ᵐ[volume]
      fun x : ℝ => (1 / 2 : ℂ) *
        (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp x : ℂ) +
         Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp (-x) : ℂ)) := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{0}ᶜ, mem_ae_iff.2 (by simp), fun x hx => ?_⟩
    dsimp only
    rw [μLap_eq_half_sum hx]
    push_cast
    ring
  unfold OMA.S_mo_471273.fourierTransform
  rw [integral_congr_ae hcongr, integral_const_mul, integral_add hp_int hp_neg_int]
  change (1 / 2 : ℂ) * (OMA.S_mo_471273.fourierTransform pExp ξ +
    ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (pExp (-x) : ℂ)) ≠ 0
  rw [hft_neg, fourierTransform_pExp_val ξ, fourierTransform_pExp_val (-ξ)]
  have h1 : (1 + Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have h2 : (1 - Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hden : (1 + (ξ : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    nlinarith [sq_nonneg ξ]
  have heq : (1 / 2 : ℂ) * ((1 + Complex.I * (ξ : ℂ))⁻¹ + (1 + Complex.I * ((-ξ : ℝ) : ℂ))⁻¹) =
      (1 + (ξ : ℂ) ^ 2)⁻¹ := by
    rw [show (1 + Complex.I * ((-ξ : ℝ) : ℂ)) = 1 - Complex.I * (ξ : ℂ) from by push_cast; ring]
    field_simp [h1, h2, hden]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heq]
  exact inv_ne_zero hden

lemma lconv_gammaPDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.lconvolution (fun x => ENNReal.ofReal (gammaPDF a x))
      (fun x => ENNReal.ofReal (gammaPDF b x)) volume =
      fun x => ENNReal.ofReal (gammaPDF (a + b) x) := by
  ext x
  simp only [MeasureTheory.lconvolution_def, ← sub_eq_neg_add]
  by_cases hx : 0 < x
  · have hsub : ∀ y : ℝ, ENNReal.ofReal (gammaPDF a y) * ENNReal.ofReal (gammaPDF b (x - y)) =
        Set.indicator (Set.Ioo 0 x) (fun y : ℝ =>
          ENNReal.ofReal (Real.exp (-x) / (Real.Gamma a * Real.Gamma b) *
            (y ^ (a - 1) * (x - y) ^ (b - 1)))) y := by
      intro y
      simp only [Set.indicator_apply, Set.mem_Ioo, gammaPDF]
      by_cases hy0 : 0 < y
      · by_cases hyx : y < x
        · have hxy0 : 0 < x - y := sub_pos.2 hyx
          simp only [hy0, ↓reduceIte, hxy0, hyx, and_self]
          rw [← ENNReal.ofReal_mul (by have := Real.Gamma_pos_of_pos ha; positivity)]
          congr 1
          have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
          have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
          have hexp : Real.exp (-y) * Real.exp (-(x - y)) = Real.exp (-x) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            y ^ (a - 1) * Real.exp (-y) / Real.Gamma a *
                ((x - y) ^ (b - 1) * Real.exp (-(x - y)) / Real.Gamma b)
              = (Real.exp (-y) * Real.exp (-(x - y))) / (Real.Gamma a * Real.Gamma b) *
                  (y ^ (a - 1) * (x - y) ^ (b - 1)) := by ring
            _ = Real.exp (-x) / (Real.Gamma a * Real.Gamma b) *
                  (y ^ (a - 1) * (x - y) ^ (b - 1)) := by rw [hexp]
        · have hxy0 : ¬ (0 < x - y) := by linarith
          simp [hy0, hxy0, hyx]
      · simp [hy0]
    rw [show (fun y : ℝ => ENNReal.ofReal (gammaPDF a y) * ENNReal.ofReal (gammaPDF b (x - y))) =
        Set.indicator (Set.Ioo 0 x) (fun y : ℝ =>
          ENNReal.ofReal (Real.exp (-x) / (Real.Gamma a * Real.Gamma b) *
            (y ^ (a - 1) * (x - y) ^ (b - 1)))) from funext hsub]
    rw [lintegral_indicator measurableSet_Ioo]
    have hbeta_c : ∫ y in 0..x, (y : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) - y) ^ ((b : ℂ) - 1) =
        (x : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) * Complex.betaIntegral a b :=
      Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hx
    have hGG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
      (by simpa using ha) (by simpa using hb)
    have hGab_ne : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
    have hGab_c : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
      have : ((a : ℂ) + (b : ℂ)) = ((a + b : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.2 hGab_ne
    have hbeta_val : Complex.betaIntegral a b =
        (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) := by
      have h2 : Complex.betaIntegral a b =
          Complex.Gamma a * Complex.Gamma b / Complex.Gamma ((a : ℂ) + (b : ℂ)) :=
        eq_div_of_mul_eq hGab_c (by linear_combination -hGG)
      rw [h2, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) from by push_cast; rfl, Complex.Gamma_ofReal]
      push_cast; rfl
    have hint_c : IntervalIntegrable
        (fun y : ℝ => (y : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) - y) ^ ((b : ℂ) - 1)) volume 0 x := by
      have hconv := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
        (by simpa using ha) (by simpa using hb)
      have hscaled := (IntervalIntegrable.comp_mul_right hconv (c := x⁻¹)).const_mul
        ((x : ℂ) ^ ((a : ℂ) + (b : ℂ) - 2))
      simp only [div_inv_eq_mul, zero_mul, one_mul] at hscaled
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le] at hscaled ⊢
      refine IntegrableOn.congr_fun hscaled (fun y hy => ?_) measurableSet_Ioo
      have hy0 : 0 < y := hy.1
      have hyx : y < x := hy.2
      have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      have A : (x : ℂ) ^ ((a : ℂ) + (b : ℂ) - 2) =
          (x : ℂ) ^ ((a : ℂ) - 1) * (x : ℂ) ^ ((b : ℂ) - 1) := by
        rw [← Complex.cpow_add _ _ hx']
        congr 1; ring
      rw [A, mul_assoc]
      calc
        (x : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) ^ ((b : ℂ) - 1) *
            (↑(y * x⁻¹) ^ ((a : ℂ) - 1) * (1 - ↑(y * x⁻¹)) ^ ((b : ℂ) - 1)))
          = ((x : ℂ) ^ ((a : ℂ) - 1) * ↑(y * x⁻¹) ^ ((a : ℂ) - 1)) *
              ((x : ℂ) ^ ((b : ℂ) - 1) * (1 - ↑(y * x⁻¹)) ^ ((b : ℂ) - 1)) := by ring
        _ = (y : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) - y) ^ ((b : ℂ) - 1) := by
            congr 1
            · rw [← Complex.mul_cpow_ofReal_nonneg hx.le (mul_nonneg hy0.le (inv_nonneg.2 hx.le)),
                Complex.ofReal_mul, Complex.ofReal_inv, mul_left_comm, mul_inv_cancel₀ hx', mul_one]
            · rw [show (1 : ℂ) - ↑(y * x⁻¹) = ↑(1 - y * x⁻¹) from by push_cast; rfl,
                ← Complex.mul_cpow_ofReal_nonneg hx.le (sub_nonneg.2 (by
                  rw [← div_eq_mul_inv]; exact (div_le_one hx).2 hyx.le)),
                Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv,
                mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hx', mul_one]
    have hbeta_real : ∫ y in Set.Ioo 0 x, y ^ (a - 1) * (x - y) ^ (b - 1) =
        x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
      have hre := congrArg Complex.re hbeta_c
      rw [hbeta_val, show (x : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) = ((x ^ (a + b - 1) : ℝ) : ℂ) from by
        rw [show (a : ℂ) + (b : ℂ) - 1 = ((a + b - 1 : ℝ) : ℂ) from by push_cast; ring,
          ← Complex.ofReal_cpow hx.le]] at hre
      simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c] at hre
      rw [intervalIntegral.integral_of_le hx.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hre
      rw [← hre]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hy0 : 0 < y := hy.1
      have hxy0 : 0 < x - y := sub_pos.2 hy.2
      have hcy : ((y ^ (a - 1) : ℝ) : ℂ) = (y : ℂ) ^ ((a : ℂ) - 1) := by
        rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hy0.le]
      have hcxy : (((x - y) ^ (b - 1) : ℝ) : ℂ) = ((x : ℂ) - y) ^ ((b : ℂ) - 1) := by
        rw [show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) from by push_cast; rfl,
          show (x : ℂ) - y = ((x - y : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hxy0.le]
      simp only [Complex.reCLM_apply, ← hcy, ← hcxy, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hint_real : IntegrableOn (fun y : ℝ =>
        Real.exp (-x) / (Real.Gamma a * Real.Gamma b) * (y ^ (a - 1) * (x - y) ^ (b - 1)))
        (Set.Ioo 0 x) volume := by
      have hint_c' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).1 hint_c
      have hint_r' := Complex.reCLM.integrable_comp hint_c'
      refine (IntegrableOn.congr_fun hint_r' (fun y hy => ?_) measurableSet_Ioo).const_mul _
      have hy0 : 0 < y := hy.1
      have hxy0 : 0 < x - y := sub_pos.2 hy.2
      have hcy : ((y ^ (a - 1) : ℝ) : ℂ) = (y : ℂ) ^ ((a : ℂ) - 1) := by
        rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hy0.le]
      have hcxy : (((x - y) ^ (b - 1) : ℝ) : ℂ) = ((x : ℂ) - y) ^ ((b : ℂ) - 1) := by
        rw [show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) from by push_cast; rfl,
          show (x : ℂ) - y = ((x - y : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hxy0.le]
      simp only [Complex.reCLM_apply, ← hcy, ← hcxy, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 x)] fun y : ℝ =>
        Real.exp (-x) / (Real.Gamma a * Real.Gamma b) * (y ^ (a - 1) * (x - y) ^ (b - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy0 : 0 < y := hy.1
      have hxy0 : 0 < x - y := sub_pos.2 hy.2
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real hnonneg, integral_const_mul, hbeta_real]
    congr 1
    unfold gammaPDF
    rw [if_pos hx]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    field_simp [hGa, hGb, hGab_ne]
  · have hzero : ∀ y : ℝ, ENNReal.ofReal (gammaPDF a y) * ENNReal.ofReal (gammaPDF b (x - y)) = 0 := by
      intro y
      unfold gammaPDF
      by_cases hy : 0 < y
      · have hxy : ¬ (0 < x - y) := by linarith
        simp [hy, hxy]
      · simp [hy]
    rw [show (fun y : ℝ => ENNReal.ofReal (gammaPDF a y) * ENNReal.ofReal (gammaPDF b (x - y))) =
        fun _ => 0 from funext hzero, lintegral_zero]
    simp only [gammaPDF, if_neg hx, ENNReal.ofReal_zero]

lemma lconvPow_gammaPDF {a : ℝ} (ha : 0 < a) (k : ℕ) :
    OMA.S_mo_471273.lconvPow (fun x => ENNReal.ofReal (gammaPDF a x)) k =
      fun x => ENNReal.ofReal (gammaPDF (((k : ℝ) + 1) * a) x) := by
  induction k with
  | zero =>
      simp [OMA.S_mo_471273.lconvPow]
  | succ k ih =>
      simp only [OMA.S_mo_471273.lconvPow, ih]
      have hka : 0 < ((k : ℝ) + 1) * a := by positivity
      rw [lconv_gammaPDF hka ha]
      ext x; congr 2; push_cast; ring

lemma isInfDivPDF_pExp : OMA.S_mo_471273.IsInfDivPDF pExp := by
  refine ⟨pExp_isPDF, fun n => ?_⟩
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨gammaPDF (1 / ((n : ℝ) + 1)), gammaPDF_isPDF ha, ?_⟩
  rw [lconvPow_gammaPDF ha n]
  have h1 : (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) = 1 := by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn]
  rw [h1, gammaPDF_one_eq_pExp]

lemma lconvolution_congr_ae {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ≥0∞}
    (hφ : φ₁ =ᵐ[volume] φ₂) (hψ : ψ₁ =ᵐ[volume] ψ₂) :
    MeasureTheory.lconvolution φ₁ ψ₁ volume = MeasureTheory.lconvolution φ₂ ψ₂ volume := by
  ext x
  simp only [MeasureTheory.lconvolution_def, ← sub_eq_neg_add]
  have hψ' : (fun y => ψ₁ (x - y)) =ᵐ[volume] (fun y => ψ₂ (x - y)) := by
    have hmp := Measure.measurePreserving_sub_left volume x
    exact hmp.quasiMeasurePreserving.ae_eq_comp hψ
  refine lintegral_congr_ae ?_
  filter_upwards [hφ, hψ'] with y hy1 hy2
  simp only [sub_eq_add_neg] at hy2 ⊢
  rw [hy1, hy2]

lemma lconvPow_lconvolution {φ ψ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) (k : ℕ) :
    OMA.S_mo_471273.lconvPow (MeasureTheory.lconvolution φ ψ volume) k =
      MeasureTheory.lconvolution (OMA.S_mo_471273.lconvPow φ k) (OMA.S_mo_471273.lconvPow ψ k) volume := by
  have hmeasPow : ∀ (f : ℝ → ℝ≥0∞) (m : ℕ), Measurable f →
      Measurable (OMA.S_mo_471273.lconvPow f m) := by
    intro f m hf
    induction m with
    | zero => exact hf
    | succ m ihm => exact MeasureTheory.measurable_lconvolution volume ihm hf
  induction k with
  | zero => simp [OMA.S_mo_471273.lconvPow]
  | succ k ih =>
      simp only [OMA.S_mo_471273.lconvPow, ih]
      have h1 := hmeasPow φ k hφ
      have h2 := hmeasPow ψ k hψ
      rw [← MeasureTheory.lconvolution_assoc h1 h2 (MeasureTheory.measurable_lconvolution volume hφ hψ),
        MeasureTheory.lconvolution_assoc h2 hφ hψ,
        MeasureTheory.lconvolution_comm (f := OMA.S_mo_471273.lconvPow ψ k) (g := φ),
        ← MeasureTheory.lconvolution_assoc hφ h2 hψ,
        MeasureTheory.lconvolution_assoc h1 hφ (MeasureTheory.measurable_lconvolution volume h2 hψ)]

lemma lconvPow_neg {φ : ℝ → ℝ≥0∞} (k : ℕ) :
    OMA.S_mo_471273.lconvPow (fun x => φ (-x)) k =
      fun x => OMA.S_mo_471273.lconvPow φ k (-x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext x
      simp only [OMA.S_mo_471273.lconvPow, MeasureTheory.lconvolution_def, ih]
      rw [← lintegral_neg_eq_self (μ := volume)]
      congr 1; ext y
      simp [add_comm]

lemma lconvolution_pExp_pExpNeg (x : ℝ) :
    MeasureTheory.lconvolution (fun t => ENNReal.ofReal (pExp t))
      (fun t => ENNReal.ofReal (pExp (-t))) volume x = ENNReal.ofReal (μLap x) := by
  simp only [MeasureTheory.lconvolution_def]
  have heq : (fun y : ℝ => ENNReal.ofReal (pExp y) * ENNReal.ofReal (pExp (-(-y + x)))) =
      fun y : ℝ => ENNReal.ofReal (pExp (y - x) * pExp y) := by
    ext y
    rw [← ENNReal.ofReal_mul (pExp_nonneg y),
      show pExp (-(-y + x)) = pExp (y - x) from by congr 1; ring, mul_comm]
  rw [heq]
  have hint : Integrable (fun y : ℝ => pExp (y - x) * pExp y) volume := by
    refine pExp_integrable.norm.mono' ?_ ?_
    · exact ((measurable_pExp.comp (measurable_id.sub_const x)).mul measurable_pExp).aestronglyMeasurable
    · filter_upwards with y
      have hb : pExp (y - x) ≤ 1 := by
        unfold pExp
        split_ifs with h
        · rw [Real.exp_le_one_iff]; linarith
        · exact zero_le_one
      have hnn : 0 ≤ pExp (y - x) * pExp y := mul_nonneg (pExp_nonneg _) (pExp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (pExp_nonneg y)]
      exact mul_le_of_le_one_left (pExp_nonneg y) hb
  have hnn : 0 ≤ᵐ[volume] fun y : ℝ => pExp (y - x) * pExp y :=
    Filter.Eventually.of_forall fun y => mul_nonneg (pExp_nonneg _) (pExp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, μLap_eq_conv x]

lemma isInfDivPDF_μLap : OMA.S_mo_471273.IsInfDivPDF μLap := by
  refine ⟨μLap_isPDF, fun n => ?_⟩
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let g : ℝ → ℝ := gammaPDF (1 / ((n : ℝ) + 1))
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  let φNeg : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g (-x))
  let hENN : ℝ → ℝ≥0∞ := MeasureTheory.lconvolution φ φNeg volume
  let h : ℝ → ℝ := fun x => (hENN x).toReal
  have hg_pdf := gammaPDF_isPDF ha
  have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp hg_pdf.1
  have hφNeg_meas : Measurable φNeg := ENNReal.measurable_ofReal.comp (hg_pdf.1.comp measurable_neg)
  have hhENN_meas : Measurable hENN := MeasureTheory.measurable_lconvolution volume hφ_meas hφNeg_meas
  have hh_meas : Measurable h := hhENN_meas.ennreal_toReal
  have hlint_g : ∫⁻ x : ℝ, φ x = 1 := by
    have hnn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall hg_pdf.2.1
    rw [← ofReal_integral_eq_lintegral_ofReal (gammaPDF_integrable ha) hnn, hg_pdf.2.2, ENNReal.ofReal_one]
  have hlint_hENN : ∫⁻ x : ℝ, hENN x = 1 := by
    simp only [hENN, MeasureTheory.lconvolution_def]
    rw [lintegral_lintegral_swap]
    · have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, φ y * φNeg (-y + x)) = φ y := fun y => by
        rw [lintegral_const_mul _ (by fun_prop)]
        have h1 : ∫⁻ x : ℝ, φNeg (-y + x) = 1 := by
          rw [lintegral_add_left_eq_self φNeg (-y)]
          change ∫⁻ x : ℝ, φ (-x) = 1
          rw [lintegral_neg_eq_self φ, hlint_g]
        rw [h1, mul_one]
      simp_rw [hinner, hlint_g]
    · exact (hφ_meas.comp measurable_snd).mul
        (hφNeg_meas.comp (measurable_snd.neg.add measurable_fst)) |>.aemeasurable
  have hae_lt_top : ∀ᵐ x ∂volume, hENN x < ⊤ :=
    ae_lt_top hhENN_meas (by rw [hlint_hENN]; exact ENNReal.one_ne_top)
  have hofReal_h : (fun x => ENNReal.ofReal (h x)) =ᵐ[volume] hENN := by
    filter_upwards [hae_lt_top] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hh_pdf : OMA.S_mo_471273.IsPDF h := by
    refine ⟨hh_meas, fun x => ENNReal.toReal_nonneg, ?_⟩
    have hint : Integrable h volume := by
      refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun x => ‖h x‖ₑ) =ᵐ[volume] hENN := by
        filter_upwards [hofReal_h] with x hx
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hx
      rw [lintegral_congr_ae heq, hlint_hENN]
      exact ENNReal.one_lt_top
    have hnn : 0 ≤ᵐ[volume] h := Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    have h1 : ENNReal.ofReal (∫ x : ℝ, h x) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, lintegral_congr_ae hofReal_h, hlint_hENN]
    exact (ENNReal.ofReal_eq_one.1 h1)
  refine ⟨h, hh_pdf, ?_⟩
  have hpow_congr : OMA.S_mo_471273.lconvPow (fun x => ENNReal.ofReal (h x)) n =ᵐ[volume]
      OMA.S_mo_471273.lconvPow hENN n := by
    cases n with
    | zero => exact hofReal_h
    | succ k =>
        simp only [OMA.S_mo_471273.lconvPow]
        have hstep : ∀ m : ℕ, OMA.S_mo_471273.lconvPow (fun x => ENNReal.ofReal (h x)) m =ᵐ[volume]
            OMA.S_mo_471273.lconvPow hENN m := by
          intro m
          induction m with
          | zero => exact hofReal_h
          | succ m ihm =>
              exact (lconvolution_congr_ae ihm hofReal_h).eventuallyEq
        exact (lconvolution_congr_ae (hstep k) hofReal_h).eventuallyEq
  refine hpow_congr.trans ?_
  rw [lconvPow_lconvolution hφ_meas hφNeg_meas n, lconvPow_neg (φ := φ) n]
  have hφ_pow : OMA.S_mo_471273.lconvPow φ n = fun x => ENNReal.ofReal (pExp x) := by
    rw [lconvPow_gammaPDF ha n]
    have h1 : (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) = 1 := by
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    rw [h1, gammaPDF_one_eq_pExp]
  rw [hφ_pow]
  exact EventuallyEq.of_eq (funext lconvolution_pExp_pExpNeg)

lemma measurable_fTest : Measurable fTest := by
  unfold fTest
  refine Measurable.ite (measurableSet_Ioo) ?_ measurable_const
  exact (Real.continuous_exp.measurable.comp measurable_neg).mul
    (Real.continuous_sin.measurable.comp (by fun_prop))

lemma integrable_fTest_sq_μLap : Integrable (fun x : ℝ => fTest x ^ 2 * μLap x) volume := by
  have hsupp : Function.support (fun x : ℝ => fTest x ^ 2 * μLap x) ⊆ Set.Icc (-1 : ℝ) 0 := by
    intro x hx
    simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, not_or] at hx
    unfold fTest at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2.le⟩
    · exact absurd rfl hx.1
  have hbound : ∀ x : ℝ, ‖fTest x ^ 2 * μLap x‖ ≤ (Real.exp 1) ^ 2 * (1 / 2 : ℝ) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (μLap_nonneg x))]
    have hμ : μLap x ≤ 1 / 2 := by
      unfold μLap
      have : Real.exp (-|x|) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [abs_nonneg x]
      linarith
    have hf : |fTest x| ≤ Real.exp 1 := by
      unfold fTest
      split_ifs with h
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          Real.exp (-x) * |Real.sin (2 * Real.pi * x)|
            ≤ Real.exp 1 * 1 := mul_le_mul (Real.exp_le_exp.2 (by linarith [h.1]))
                (Real.abs_sin_le_one _) (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp 1 := mul_one _
      · rw [abs_zero]; exact (Real.exp_pos 1).le
    have hsq : fTest x ^ 2 ≤ (Real.exp 1) ^ 2 := by
      rw [← sq_abs (fTest x)]
      exact sq_le_sq' (by linarith [abs_nonneg (fTest x), Real.exp_pos 1]) hf
    exact mul_le_mul hsq hμ (μLap_nonneg x) (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ => (Real.exp 1) ^ 2 * (1 / 2 : ℝ)) (Set.Icc (-1 : ℝ) 0) volume :=
    integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  rw [← integrable_indicator_iff measurableSet_Icc] at hint_const
  refine hint_const.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((measurable_fTest.pow_const 2).mul measurable_μLap).aestronglyMeasurable
  · by_cases hx : x ∈ Set.Icc (-1 : ℝ) 0
    · simp only [Set.indicator_of_mem hx]
      exact hbound x
    · have hz : fTest x ^ 2 * μLap x = 0 := by
        by_contra hne
        exact hx (hsupp hne)
      simp [hz, Set.indicator_of_notMem hx]

lemma conv_fTest_pExp_eq_zero {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, fTest t * pExp (y - t) = 0 := by
  have hfun : (fun t : ℝ => fTest t * pExp (y - t)) =
      Set.indicator (Set.Ioo (-1 : ℝ) 0) (fun t : ℝ => Real.exp (-y) * Real.sin (2 * Real.pi * t)) := by
    ext t
    simp only [Set.indicator_apply, Set.mem_Ioo, fTest, pExp]
    by_cases ht : -1 < t ∧ t < 0
    · have hyt : 0 < y - t := by linarith [ht.2]
      simp only [ht, ↓reduceIte, hyt, and_self]
      have hexp : Real.exp (-t) * Real.exp (-(y - t)) = Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-t) * Real.sin (2 * Real.pi * t) * Real.exp (-(y - t))
          = (Real.exp (-t) * Real.exp (-(y - t))) * Real.sin (2 * Real.pi * t) := by ring
        _ = Real.exp (-y) * Real.sin (2 * Real.pi * t) := by rw [hexp]
    · simp [ht]
  rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hsin_int : ∫ t in (-1 : ℝ)..0, Real.sin (2 * Real.pi * t) = 0 := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.sin u)
      (a := (-1 : ℝ)) (b := 0) (c := 2 * Real.pi) (by positivity)
    rw [hcomp, integral_sin]
    simp [Real.cos_neg, Real.cos_two_pi]
  rw [hsin_int, mul_zero]

lemma conv_fTest_sq_pExp_eq_zero :
    ∫ y : ℝ, (∫ t : ℝ, fTest t * pExp (y - t)) ^ 2 * pExp y = 0 := by
  have hz : ∀ y : ℝ, (∫ t : ℝ, fTest t * pExp (y - t)) ^ 2 * pExp y = 0 := by
    intro y
    by_cases hy : 0 < y
    · rw [conv_fTest_pExp_eq_zero hy]; norm_num
    · unfold pExp; simp [hy]
  simp_rw [hz]
  simp

lemma fTest_sq_μLap_integral_pos :
    0 < ∫ x : ℝ, fTest x ^ 2 * μLap x := by
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ => fTest x ^ 2 * μLap x :=
    Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (μLap_nonneg x)
  rw [integral_pos_iff_support_of_nonneg_ae hnn integrable_fTest_sq_μLap]
  have hsub : Set.Ioo (-1 / 2 : ℝ) 0 ⊆ Function.support (fun x : ℝ => fTest x ^ 2 * μLap x) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, not_or]
    refine ⟨?_, ?_⟩
    · unfold fTest
      have h10 : -1 < x ∧ x < 0 := ⟨by linarith [hx.1], hx.2⟩
      rw [if_pos h10]
      refine mul_ne_zero (Real.exp_pos _).ne' ?_
      have harg : -Real.pi < 2 * Real.pi * x ∧ 2 * Real.pi * x < 0 := by
        constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt harg.2 harg.1
      exact hneg.ne
    · unfold μLap
      positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  norm_num

end OMA.P471273

open OMA.P471273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471273.main) := by
  intro hmain
  have h0 := hmain pExp μLap pExp isInfDivPDF_pExp isInfDivPDF_μLap isInfDivPDF_pExp
    μLap_eq_conv fourierTransform_pExp_ne_zero fourierTransform_μLap_ne_zero
    fourierTransform_pExp_ne_zero fTest measurable_fTest integrable_fTest_sq_μLap
    conv_fTest_sq_pExp_eq_zero
  linarith [fTest_sq_μLap_integral_pos]

