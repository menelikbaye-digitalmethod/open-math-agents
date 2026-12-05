import OMAStatements.S_mo_67043

/-!
# Proof of MathOverflow 67043: Integrating functions of the standard normal distribution

We establish the three closed-form identities in `OMA.S_mo_67043.main`:
1. The auxiliary integral `∫ x in (0 : ℝ)..y, φ x * Φ (c * x)` via differentiation under
   the integral sign for Owen's T function `owenT`.
2. The centered integral `g b = ∫ x, φ x * (Φ (b * x)) ^ 2` via Leibniz differentiation
   under the integral sign and integration by parts on `ℝ`.
3. The general integral `∫ x, φ x * (Φ (a + b * x)) ^ 2` via completion of the square,
   the linear normal identity `∫ x, φ x * Φ (α + β * x) = Φ (α / √(1 + β ^ 2))`, and
   matching `a`-derivatives with the `a = 0` boundary value.
-/

open MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace OMA.P_mo_67043

open OMA.S_mo_67043

private lemma eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (f' x) x)
    (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have hd : Differentiable ℝ (fun t => f t - g t) := fun t => ((hf t).sub (hg t)).differentiableAt
  have hz : ∀ t, deriv (fun s => f s - g s) t = 0 := fun t =>
    ((hf t).sub (hg t)).deriv.trans (sub_self _)
  simpa [sub_eq_zero, h0] using is_const_of_deriv_eq_zero hd hz x 0

private lemma pdf_eq (x : ℝ) :
    stdNormalPDF x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [stdNormalPDF, gaussianPDFReal]

private lemma pdf_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  gaussianPDFReal_nonneg 0 1 x

private lemma pdf_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma pdf_le (x : ℝ) : stdNormalPDF x ≤ (√(2 * π))⁻¹ := by
  rw [pdf_eq]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)

private lemma pdf_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [pdf_eq]

private lemma continuous_pdf : Continuous stdNormalPDF := by
  have : stdNormalPDF = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext pdf_eq
  rw [this]
  fun_prop

private lemma integrable_pdf : Integrable stdNormalPDF :=
  integrable_gaussianPDFReal 0 1

private lemma integral_pdf : ∫ x : ℝ, stdNormalPDF x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma integrable_abs_mul_pdf : Integrable (fun x : ℝ => |x| * stdNormalPDF x) := by
  have hle : ∀ x : ℝ, ‖|x| * stdNormalPDF x‖ ≤ (√(2 * π))⁻¹ * exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (pdf_nonneg x)), pdf_eq]
    have h1 : |x| ≤ 1 + x ^ 2 / 4 := by
      have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs x]
    have h2 : |x| ≤ exp (x ^ 2 / 4) := h1.trans (by linarith [add_one_le_exp (x ^ 2 / 4)])
    calc
      |x| * ((√(2 * π))⁻¹ * exp (-x ^ 2 / 2))
          ≤ exp (x ^ 2 / 4) * ((√(2 * π))⁻¹ * exp (-x ^ 2 / 2)) := by gcongr
      _ = (√(2 * π))⁻¹ * (exp (x ^ 2 / 4) * exp (-x ^ 2 / 2)) := by ring
      _ = (√(2 * π))⁻¹ * exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
  have hint : Integrable (fun x : ℝ => (√(2 * π))⁻¹ * exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hint.mono' ?_ (ae_of_all _ hle)
  exact (continuous_abs.mul continuous_pdf).aestronglyMeasurable

private lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have hf : stdNormalPDF = fun t => (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := funext pdf_eq
  rw [hf]
  have hd : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by norm_num; ring)
  simpa [pdf_eq, mul_assoc, mul_left_comm, mul_comm] using hd.exp.const_mul (√(2 * π))⁻¹

private lemma cdf_eq_sub (a b : ℝ) :
    stdNormalCDF b - stdNormalCDF a = ∫ x in a..b, stdNormalPDF x :=
  intervalIntegral.integral_Iic_sub_Iic integrable_pdf.integrableOn integrable_pdf.integrableOn

private lemma hasDerivAt_cdf (t : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF t) t := by
  have hd : HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, stdNormalPDF x) (stdNormalPDF t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_pdf.intervalIntegrable _ _)
      (continuous_pdf.stronglyMeasurableAtFilter volume (𝓝 t))
      continuous_pdf.continuousAt
  have heq : (fun s => ∫ x in (0 : ℝ)..s, stdNormalPDF x) =
      fun s => stdNormalCDF s - stdNormalCDF 0 := by
    ext s
    exact (cdf_eq_sub 0 s).symm
  rw [heq] at hd
  simpa using hd.add_const (stdNormalCDF 0)

private lemma continuous_cdf : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cdf t).continuousAt

private lemma cdf_nonneg (t : ℝ) : 0 ≤ stdNormalCDF t :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => pdf_nonneg _

private lemma cdf_le_one (t : ℝ) : stdNormalCDF t ≤ 1 := by
  calc
    stdNormalCDF t ≤ ∫ x : ℝ, stdNormalPDF x :=
      setIntegral_le_integral integrable_pdf (ae_of_all _ pdf_nonneg)
    _ = 1 := integral_pdf

private lemma cdf_neg_add (t : ℝ) : stdNormalCDF (-t) + stdNormalCDF t = 1 := by
  have hneg : stdNormalCDF (-t) = ∫ u in Set.Ioi t, stdNormalPDF u := by
    rw [stdNormalCDF, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Ioi t
    · have hmu : -u ∈ Set.Iio (-t) := by simpa using hu
      simp [hu, hmu, pdf_neg]
    · have hmu : -u ∉ Set.Iio (-t) := by simpa using hu
      simp [hu, hmu]
  have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) :=
    Set.disjoint_left.mpr fun _ (h1 : _ ≤ t) (h2 : t < _) => not_lt_of_ge h1 h2
  have hadd := setIntegral_union hdisj measurableSet_Ioi
    integrable_pdf.integrableOn integrable_pdf.integrableOn
  rw [Set.Iic_union_Ioi, setIntegral_univ, integral_pdf] at hadd
  change 1 = stdNormalCDF t + ∫ x in Set.Ioi t, stdNormalPDF x at hadd
  linarith [hneg, hadd]

private lemma cdf_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := cdf_neg_add 0
  rw [neg_zero] at h
  linarith

private lemma owenT_zero (c : ℝ) :
    owenT 0 c = (1 / (2 * π)) * arctan c := by
  simp only [owenT, zero_pow (by norm_num : 2 ≠ 0), zero_mul, neg_zero, zero_div, exp_zero]
  have hint : (∫ t in (0 : ℝ)..c, 1 / (1 + t ^ 2)) = arctan c := by
    simp_rw [one_div]
    simp [integral_inv_one_add_sq]
  rw [hint]

private lemma hasDerivAt_owenT_left (h₀ c : ℝ) :
    HasDerivAt (fun h => owenT h c) (-stdNormalPDF h₀ * (stdNormalCDF (c * h₀) - 1 / 2)) h₀ := by
  let F : ℝ → ℝ → ℝ := fun h t => exp (-(h ^ 2 * (1 + t ^ 2)) / 2) / (1 + t ^ 2)
  let F' : ℝ → ℝ → ℝ := fun h t => -h * exp (-(h ^ 2 * (1 + t ^ 2)) / 2)
  have hcont_F : ∀ h : ℝ, Continuous (F h) := fun h =>
    Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
  have hcont_F' : Continuous (F' h₀) := by dsimp [F']; fun_prop
  have hF_meas : ∀ᶠ h in 𝓝 h₀, AEStronglyMeasurable (F h) (volume.restrict (Set.uIoc 0 c)) := by
    filter_upwards with h
    exact (hcont_F h).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F h₀) volume 0 c :=
    (hcont_F h₀).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' h₀) (volume.restrict (Set.uIoc 0 c)) :=
    hcont_F'.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 c → ∀ h ∈ Metric.ball h₀ 1,
      ‖F' h t‖ ≤ |h₀| + 1 := by
    filter_upwards with t _ h hh
    rw [Metric.mem_ball, Real.dist_eq] at hh
    have hha : |h| ≤ |h₀| + 1 := by
      have : |h| - |h₀| ≤ |h - h₀| := abs_sub_abs_le_abs_sub h h₀
      linarith
    have hexp : exp (-(h ^ 2 * (1 + t ^ 2)) / 2) ≤ 1 := by
      refine exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (by norm_num))
      exact mul_nonneg (sq_nonneg h) (by positivity)
    rw [show F' h t = -h * exp (-(h ^ 2 * (1 + t ^ 2)) / 2) from rfl, norm_mul, norm_neg,
      Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    nlinarith [abs_nonneg h, exp_pos (-(h ^ 2 * (1 + t ^ 2)) / 2)]
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 c → ∀ h ∈ Metric.ball h₀ 1,
      HasDerivAt (fun x => F x t) (F' h t) h := by
    filter_upwards with t _ h _
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have hd : HasDerivAt (fun x : ℝ => -(x ^ 2 * (1 + t ^ 2)) / 2) (-h * (1 + t ^ 2)) h :=
      (((hasDerivAt_pow 2 h).mul_const (1 + t ^ 2)).neg.div_const 2).congr_deriv (by norm_num; ring)
    have he := hd.exp.div_const (1 + t ^ 2)
    exact he.congr_deriv (by dsimp only [F']; field_simp [h1.ne'])
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds h₀ zero_lt_one) hF_meas hF_int hF'_meas
    h_bound intervalIntegrable_const h_diff).2
  have hsmul := hleib.const_mul (1 / (2 * π))
  have hval : (1 / (2 * π)) * ∫ t in (0 : ℝ)..c, F' h₀ t =
      -stdNormalPDF h₀ * (stdNormalCDF (c * h₀) - 1 / 2) := by
    have hF'eq : (fun t => F' h₀ t) =
        fun t => (-h₀ * exp (-h₀ ^ 2 / 2)) * exp (-(h₀ * t) ^ 2 / 2) := by
      ext t
      simp only [F']
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hF'eq, intervalIntegral.integral_const_mul]
    by_cases hh0 : h₀ = 0
    · subst hh0
      simp [cdf_zero]
    · have hsub : h₀ * ∫ t in (0 : ℝ)..c, exp (-(h₀ * t) ^ 2 / 2) =
          ∫ u in (0 : ℝ)..(c * h₀), exp (-u ^ 2 / 2) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun u : ℝ => exp (-u ^ 2 / 2)) hh0 (a := (0 : ℝ)) (b := c)
        simp only [mul_zero, smul_eq_mul, mul_comm h₀ c] at hcomp
        rw [hcomp]
        field_simp [hh0]
      have hexp_pdf : ∀ u : ℝ, exp (-u ^ 2 / 2) = √(2 * π) * stdNormalPDF u := by
        intro u
        rw [pdf_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have hint_u : ∫ u in (0 : ℝ)..(c * h₀), exp (-u ^ 2 / 2) =
          √(2 * π) * (stdNormalCDF (c * h₀) - 1 / 2) := by
        simp_rw [hexp_pdf]
        rw [intervalIntegral.integral_const_mul, ← cdf_eq_sub 0 (c * h₀), cdf_zero]
      calc
        (1 / (2 * π)) * ((-h₀ * exp (-h₀ ^ 2 / 2)) * ∫ t in (0 : ℝ)..c, exp (-(h₀ * t) ^ 2 / 2))
            = -(1 / (2 * π)) * exp (-h₀ ^ 2 / 2) *
                (h₀ * ∫ t in (0 : ℝ)..c, exp (-(h₀ * t) ^ 2 / 2)) := by ring
        _ = -(1 / (2 * π)) * exp (-h₀ ^ 2 / 2) *
              (√(2 * π) * (stdNormalCDF (c * h₀) - 1 / 2)) := by rw [hsub, hint_u]
        _ = -((√(2 * π))⁻¹ * exp (-h₀ ^ 2 / 2)) * (stdNormalCDF (c * h₀) - 1 / 2) := by
              have hpos : √(2 * π) ≠ 0 := by positivity
              field_simp [hpos]
              rw [Real.sq_sqrt (by positivity)]
        _ = -stdNormalPDF h₀ * (stdNormalCDF (c * h₀) - 1 / 2) := by rw [pdf_eq]
  exact hsmul.congr_deriv hval

private lemma aux_integral (y c : ℝ) :
    ∫ x in (0 : ℝ)..y, stdNormalPDF x * stdNormalCDF (c * x) =
      (1 / 2) * stdNormalCDF y - 1 / 4 + (1 / (2 * π)) * arctan c - owenT y c := by
  let L : ℝ → ℝ := fun z => ∫ x in (0 : ℝ)..z, stdNormalPDF x * stdNormalCDF (c * x)
  let R : ℝ → ℝ := fun z =>
    (1 / 2) * stdNormalCDF z - 1 / 4 + (1 / (2 * π)) * arctan c - owenT z c
  have hcont : Continuous (fun x : ℝ => stdNormalPDF x * stdNormalCDF (c * x)) :=
    continuous_pdf.mul (continuous_cdf.comp (continuous_const.mul continuous_id))
  have hL : ∀ z, HasDerivAt L (stdNormalPDF z * stdNormalCDF (c * z)) z := fun z =>
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 z))
      hcont.continuousAt
  have hR : ∀ z, HasDerivAt R (stdNormalPDF z * stdNormalCDF (c * z)) z := fun z => by
    have h1 := ((hasDerivAt_cdf z).const_mul (1 / 2 : ℝ)).sub_const (1 / 4 : ℝ)
    have h2 := (h1.add_const ((1 / (2 * π)) * arctan c)).sub (hasDerivAt_owenT_left z c)
    exact h2.congr_deriv (by ring)
  have h0 : L 0 = R 0 := by
    simp only [L, R, intervalIntegral.integral_same, cdf_zero, owenT_zero]
    ring
  exact eq_of_hasDerivAt_eq hL hR h0 y

private lemma integrable_pdf_mul_bdd {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ x : ℝ, |f x| ≤ C) :
    Integrable (fun x : ℝ => stdNormalPDF x * f x) := by
  refine (integrable_pdf.const_mul C).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (continuous_pdf.mul hf).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pdf_nonneg x), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (pdf_nonneg x)

private lemma integrable_x_pdf_mul_bdd {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ x : ℝ, |f x| ≤ C) :
    Integrable (fun x : ℝ => x * stdNormalPDF x * f x) := by
  refine (integrable_abs_mul_pdf.const_mul C).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_id.mul continuous_pdf).mul hf).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pdf_nonneg x), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (mul_nonneg (abs_nonneg x) (pdf_nonneg x))

private lemma hasDerivAt_g (b₀ : ℝ) :
    HasDerivAt (fun b => ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (b * x)) ^ 2)
      (∫ x : ℝ, 2 * x * stdNormalPDF x * stdNormalCDF (b₀ * x) * stdNormalPDF (b₀ * x)) b₀ := by
  let F : ℝ → ℝ → ℝ := fun b x => stdNormalPDF x * (stdNormalCDF (b * x)) ^ 2
  let F' : ℝ → ℝ → ℝ := fun b x =>
    2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x)
  have hF_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (F b) volume := by
    filter_upwards with b
    exact (show Continuous (F b) by
      have : Continuous (fun x : ℝ => stdNormalCDF (b * x)) :=
        continuous_cdf.comp (continuous_const.mul continuous_id)
      exact continuous_pdf.mul (this.pow 2)).aestronglyMeasurable
  have hF_int : Integrable (F b₀) volume := by
    refine integrable_pdf_mul_bdd ((continuous_cdf.comp (continuous_const.mul continuous_id)).pow 2) 1
      fun x => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (cdf_nonneg _) (cdf_le_one _)
  have hF'_meas : AEStronglyMeasurable (F' b₀) volume :=
    (show Continuous (F' b₀) by
      have hc1 : Continuous (fun x : ℝ => stdNormalCDF (b₀ * x)) :=
        continuous_cdf.comp (continuous_const.mul continuous_id)
      have hc2 : Continuous (fun x : ℝ => stdNormalPDF (b₀ * x)) :=
        continuous_pdf.comp (continuous_const.mul continuous_id)
      exact (((continuous_const.mul continuous_id).mul continuous_pdf).mul hc1).mul hc2).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ b ∈ Metric.ball b₀ 1,
      ‖F' b x‖ ≤ 2 * (√(2 * π))⁻¹ * (|x| * stdNormalPDF x) := by
    filter_upwards with x b _
    rw [show F' b x = (x * stdNormalPDF x) * (2 * stdNormalCDF (b * x) * stdNormalPDF (b * x))
      by simp only [F']; ring, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pdf_nonneg x)]
    have h1 : |2 * stdNormalCDF (b * x) * stdNormalPDF (b * x)| ≤ 2 * (√(2 * π))⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (cdf_nonneg _),
        abs_of_nonneg (pdf_nonneg _)]
      have hc := cdf_le_one (b * x)
      have hp := pdf_le (b * x)
      nlinarith [cdf_nonneg (b * x), pdf_nonneg (b * x)]
    calc
      |x| * stdNormalPDF x * |2 * stdNormalCDF (b * x) * stdNormalPDF (b * x)|
          ≤ |x| * stdNormalPDF x * (2 * (√(2 * π))⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg x) (pdf_nonneg x))
      _ = 2 * (√(2 * π))⁻¹ * (|x| * stdNormalPDF x) := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ b ∈ Metric.ball b₀ 1,
      HasDerivAt (fun t => F t x) (F' b x) b := by
    filter_upwards with x b _
    have hlin : HasDerivAt (fun t : ℝ => t * x) x b := by
      simpa using (hasDerivAt_id b).mul_const x
    have hcdf := (hasDerivAt_cdf (b * x)).comp b hlin
    have hsq := (hcdf.mul hcdf).const_mul (stdNormalPDF x)
    have hFeq : (fun t => F t x) = fun t => stdNormalPDF x * (stdNormalCDF (t * x) * stdNormalCDF (t * x)) := by
      ext t; simp only [F, sq]
    rw [hFeq]
    exact hsq.congr_deriv (by simp only [F', Function.comp_apply]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds b₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_abs_mul_pdf.const_mul _) h_diff).2

private lemma integral_pdf_mul_pdf_sq (b : ℝ) :
    ∫ x : ℝ, stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2 = 1 / (2 * π * √(1 + 2 * b ^ 2)) := by
  have heq : (fun x : ℝ => stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2) =
      fun x => (√(2 * π))⁻¹ ^ 3 * exp (-((1 + 2 * b ^ 2) / 2) * x ^ 2) := by
    ext x
    rw [pdf_eq x, pdf_eq (b * x)]
    have hexp : exp (-x ^ 2 / 2) * (exp (-(b * x) ^ 2 / 2)) ^ 2 =
        exp (-((1 + 2 * b ^ 2) / 2) * x ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc
      (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * ((√(2 * π))⁻¹ * exp (-(b * x) ^ 2 / 2)) ^ 2
          = (√(2 * π))⁻¹ ^ 3 * (exp (-x ^ 2 / 2) * (exp (-(b * x) ^ 2 / 2)) ^ 2) := by ring
      _ = (√(2 * π))⁻¹ ^ 3 * exp (-((1 + 2 * b ^ 2) / 2) * x ^ 2) := by rw [hexp]
  rw [heq, integral_const_mul, integral_gaussian]
  have h1 : 0 < 2 * π := by positivity
  have h2 : 0 < 1 + 2 * b ^ 2 := by positivity
  have harg : π / ((1 + 2 * b ^ 2) / 2) = (2 * π) / (1 + 2 * b ^ 2) := by field_simp
  rw [harg, Real.sqrt_div (by positivity)]
  have hsq : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt (by positivity)
  have hne1 : √(2 * π) ≠ 0 := by positivity
  have hne2 : √(1 + 2 * b ^ 2) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  nlinarith [hsq]

private lemma ibp_g (b : ℝ) :
    (1 + b ^ 2) * (∫ x : ℝ, 2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x)) =
      2 * b * ∫ x : ℝ, stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2 := by
  let u : ℝ → ℝ := stdNormalPDF
  let u' : ℝ → ℝ := fun x => -x * stdNormalPDF x
  let v : ℝ → ℝ := fun x => 2 * stdNormalCDF (b * x) * stdNormalPDF (b * x)
  let v' : ℝ → ℝ := fun x =>
    2 * b * (stdNormalPDF (b * x)) ^ 2 - b ^ 2 * (2 * x * stdNormalCDF (b * x) * stdNormalPDF (b * x))
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_pdf x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ => by
    have hlin : HasDerivAt (fun t : ℝ => b * t) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have h1 : HasDerivAt (fun t : ℝ => stdNormalCDF (b * t)) (stdNormalPDF (b * x) * b) x :=
      (hasDerivAt_cdf (b * x)).comp x hlin
    have h2 : HasDerivAt (fun t : ℝ => stdNormalPDF (b * t)) (-(b * x) * stdNormalPDF (b * x) * b) x :=
      (hasDerivAt_pdf (b * x)).comp x hlin
    have h3 := (h1.const_mul 2).mul h2
    exact h3.congr_deriv (by simp only [v']; ring)
  have hcv : Continuous v :=
    ((continuous_const.mul (continuous_cdf.comp (continuous_const.mul continuous_id))).mul
      (continuous_pdf.comp (continuous_const.mul continuous_id)))
  have hv_bdd : ∀ x : ℝ, |v x| ≤ 2 * (√(2 * π))⁻¹ := fun x => by
    simp only [v, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (cdf_nonneg _), abs_of_nonneg (pdf_nonneg _)]
    have hc := cdf_le_one (b * x)
    have hp := pdf_le (b * x)
    nlinarith [cdf_nonneg (b * x), pdf_nonneg (b * x)]
  have huv : Integrable (u * v) := integrable_pdf_mul_bdd hcv _ hv_bdd
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun x => x * stdNormalPDF x * (-v x) := by
      ext x; simp only [Pi.mul_apply, u']; ring
    rw [heq]
    exact integrable_x_pdf_mul_bdd hcv.neg (2 * (√(2 * π))⁻¹) fun x => by
      simpa [abs_neg] using hv_bdd x
  have huv' : Integrable (u * v') := by
    have ht1 : Integrable (fun x : ℝ => stdNormalPDF x * (2 * b * (stdNormalPDF (b * x)) ^ 2)) := by
      refine integrable_pdf_mul_bdd
        (continuous_const.mul ((continuous_pdf.comp (continuous_const.mul continuous_id)).pow 2))
        (2 * |b| * (√(2 * π))⁻¹ ^ 2) fun x => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg (stdNormalPDF (b * x)))]
      have hp := pdf_le (b * x)
      have hp2 : (stdNormalPDF (b * x)) ^ 2 ≤ (√(2 * π))⁻¹ ^ 2 := by
        nlinarith [pdf_nonneg (b * x)]
      exact mul_le_mul_of_nonneg_left hp2 (by positivity)
    have ht2 : Integrable (fun x : ℝ => x * stdNormalPDF x * (2 * b ^ 2 * stdNormalCDF (b * x) * stdNormalPDF (b * x))) := by
      refine integrable_x_pdf_mul_bdd
        (((continuous_const.mul (continuous_cdf.comp (continuous_const.mul continuous_id))).mul
          (continuous_pdf.comp (continuous_const.mul continuous_id))))
        (2 * b ^ 2 * (√(2 * π))⁻¹) fun x => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * b ^ 2),
        abs_of_nonneg (cdf_nonneg _), abs_of_nonneg (pdf_nonneg _)]
      have hc := cdf_le_one (b * x)
      have hp := pdf_le (b * x)
      calc
        2 * b ^ 2 * stdNormalCDF (b * x) * stdNormalPDF (b * x)
            ≤ 2 * b ^ 2 * 1 * (√(2 * π))⁻¹ := by gcongr; exact pdf_nonneg _
        _ = 2 * b ^ 2 * (√(2 * π))⁻¹ := by ring
    have heq : u * v' = fun x =>
        stdNormalPDF x * (2 * b * (stdNormalPDF (b * x)) ^ 2) -
          x * stdNormalPDF x * (2 * b ^ 2 * stdNormalCDF (b * x) * stdNormalPDF (b * x)) := by
      ext x
      simp only [Pi.mul_apply, u, v']
      ring
    rw [heq]
    exact ht1.sub ht2
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have ht1 : Integrable (fun x : ℝ => 2 * b * (stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2)) := by
    refine (integrable_pdf_mul_bdd ((continuous_pdf.comp (continuous_const.mul continuous_id)).pow 2)
      ((√(2 * π))⁻¹ ^ 2) fun x => ?_).const_mul _
    rw [abs_of_nonneg (sq_nonneg _)]
    change stdNormalPDF (b * x) ^ 2 ≤ (√(2 * π))⁻¹ ^ 2
    exact pow_le_pow_left₀ (pdf_nonneg _) (pdf_le _) 2
  have ht2 : Integrable (fun x : ℝ =>
      b ^ 2 * (2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x))) := by
    refine ((integrable_x_pdf_mul_bdd hcv _ hv_bdd).const_mul (b ^ 2)).congr
      (ae_of_all _ fun x => ?_)
    simp only [v]
    ring
  have hlhs : ∫ x : ℝ, u x * v' x =
      (2 * b * ∫ x : ℝ, stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2) -
        b ^ 2 * ∫ x : ℝ, 2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x) := by
    have hsplit : (fun x : ℝ => u x * v' x) = fun x =>
        2 * b * (stdNormalPDF x * (stdNormalPDF (b * x)) ^ 2) -
          b ^ 2 * (2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x)) := by
      ext x; simp only [u, v']; ring
    rw [hsplit, integral_sub ht1 ht2, integral_const_mul, integral_const_mul]
  have hrhs : -∫ x : ℝ, u' x * v x =
      ∫ x : ℝ, 2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x) := by
    have heq : (fun x : ℝ => -(u' x * v x)) =
        fun x => 2 * x * stdNormalPDF x * stdNormalCDF (b * x) * stdNormalPDF (b * x) := by
      ext x; simp only [u', v]; ring
    rw [← integral_neg]
    congr 1
  rw [hlhs, hrhs] at hibp
  linarith

private lemma centered_sq_integral (b : ℝ) :
    ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (b * x)) ^ 2 =
      1 / 4 + (1 / (2 * π)) * arcsin (b ^ 2 / (1 + b ^ 2)) := by
  let L : ℝ → ℝ := fun t => ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (t * x)) ^ 2
  let R : ℝ → ℝ := fun t => 1 / 4 + (1 / (2 * π)) * arcsin (t ^ 2 / (1 + t ^ 2))
  let D : ℝ → ℝ := fun t => t / (π * (1 + t ^ 2) * √(1 + 2 * t ^ 2))
  have hL : ∀ t, HasDerivAt L (D t) t := fun t => by
    have hd := hasDerivAt_g t
    have hibp := ibp_g t
    rw [integral_pdf_mul_pdf_sq t] at hibp
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hval : ∫ x : ℝ, 2 * x * stdNormalPDF x * stdNormalCDF (t * x) * stdNormalPDF (t * x) = D t := by
      dsimp only [D]
      have hne1 : 1 + t ^ 2 ≠ 0 := hpos.ne'
      have hne2 : √(1 + 2 * t ^ 2) ≠ 0 := by positivity
      have hne3 : π ≠ 0 := pi_ne_zero
      apply eq_of_sub_eq_zero
      have hdiv := congrArg (fun z => z / (1 + t ^ 2)) hibp
      field_simp [hne1, hne2, hne3] at hdiv ⊢
      linarith
    rwa [hval] at hd
  have hR : ∀ t, HasDerivAt R (D t) t := fun t => by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hu : HasDerivAt (fun z : ℝ => z ^ 2 / (1 + z ^ 2))
        ((2 * t * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      ((hasDerivAt_pow 2 t).div ((hasDerivAt_pow 2 t).const_add 1) hpos.ne').congr_deriv
        (by norm_num)
    have hlt : t ^ 2 / (1 + t ^ 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hgt : -1 < t ^ 2 / (1 + t ^ 2) := by
      have : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
      linarith
    have ha := (hasDerivAt_arcsin hgt.ne' hlt.ne).comp t hu
    have hsqrt : √(1 - (t ^ 2 / (1 + t ^ 2)) ^ 2) = √(1 + 2 * t ^ 2) / (1 + t ^ 2) := by
      have hid : 1 - (t ^ 2 / (1 + t ^ 2)) ^ 2 = (1 + 2 * t ^ 2) / (1 + t ^ 2) ^ 2 := by
        field_simp [hpos.ne']
        ring
      rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
    have hR' := (ha.const_mul (1 / (2 * π))).const_add (1 / 4 : ℝ)
    refine hR'.congr_deriv ?_
    dsimp only [D]
    rw [hsqrt]
    have hne1 : 1 + t ^ 2 ≠ 0 := hpos.ne'
    have hne2 : √(1 + 2 * t ^ 2) ≠ 0 := by positivity
    have hne3 : π ≠ 0 := pi_ne_zero
    field_simp [hne1, hne2, hne3]
    ring
  have h0 : L 0 = R 0 := by
    simp only [L, R, zero_mul, cdf_zero, sq]
    rw [integral_mul_const, integral_pdf]
    norm_num
  exact eq_of_hasDerivAt_eq hL hR h0 b

private lemma pdf_mul_pdf_affine_eq (α β x : ℝ) :
    stdNormalPDF x * stdNormalPDF (α + β * x) =
      (1 / √(1 + β ^ 2)) * stdNormalPDF (α / √(1 + β ^ 2)) *
        (√(1 + β ^ 2) * stdNormalPDF (√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2)))) := by
  have hpos : 0 < 1 + β ^ 2 := by positivity
  have hne : √(1 + β ^ 2) ≠ 0 := by positivity
  rw [pdf_eq x, pdf_eq (α + β * x), pdf_eq (α / √(1 + β ^ 2)),
    pdf_eq (√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2)))]
  have hexp :
      -x ^ 2 / 2 + -(α + β * x) ^ 2 / 2 =
        -(α / √(1 + β ^ 2)) ^ 2 / 2 + -(√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2))) ^ 2 / 2 := by
    rw [div_pow, mul_pow, sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  calc
    (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * ((√(2 * π))⁻¹ * exp (-(α + β * x) ^ 2 / 2))
        = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (exp (-x ^ 2 / 2) * exp (-(α + β * x) ^ 2 / 2)) := by ring
    _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
          (exp (-(α / √(1 + β ^ 2)) ^ 2 / 2) *
            exp (-(√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2))) ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp]
    _ = (1 / √(1 + β ^ 2)) * ((√(2 * π))⁻¹ * exp (-(α / √(1 + β ^ 2)) ^ 2 / 2)) *
          (√(1 + β ^ 2) * ((√(2 * π))⁻¹ *
            exp (-(√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2))) ^ 2 / 2))) := by
          field_simp [hne]

private lemma integral_pdf_mul_pdf_affine (α β : ℝ) :
    ∫ x : ℝ, stdNormalPDF x * stdNormalPDF (α + β * x) =
      (1 / √(1 + β ^ 2)) * stdNormalPDF (α / √(1 + β ^ 2)) := by
  have heq : (fun x : ℝ => stdNormalPDF x * stdNormalPDF (α + β * x)) = fun x =>
      ((1 / √(1 + β ^ 2)) * stdNormalPDF (α / √(1 + β ^ 2)) * √(1 + β ^ 2)) *
        stdNormalPDF (√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2))) := by
    ext x
    rw [pdf_mul_pdf_affine_eq α β x]
    ring
  rw [heq, integral_const_mul]
  have hpos : 0 < √(1 + β ^ 2) := by positivity
  have h1 : ∫ x : ℝ, stdNormalPDF (√(1 + β ^ 2) * (x + α * β / (1 + β ^ 2))) =
      ∫ x : ℝ, stdNormalPDF (√(1 + β ^ 2) * x) :=
    integral_add_right_eq_self (fun x => stdNormalPDF (√(1 + β ^ 2) * x)) _
  have h2 : ∫ x : ℝ, stdNormalPDF (√(1 + β ^ 2) * x) = (√(1 + β ^ 2))⁻¹ := by
    rw [MeasureTheory.Measure.integral_comp_mul_left stdNormalPDF √(1 + β ^ 2),
      smul_eq_mul, abs_inv, abs_of_pos hpos, integral_pdf, mul_one]
  rw [h1, h2]
  field_simp [hpos.ne']

private lemma linear_normal_integral (α β : ℝ) :
    ∫ x : ℝ, stdNormalPDF x * stdNormalCDF (α + β * x) = stdNormalCDF (α / √(1 + β ^ 2)) := by
  let L : ℝ → ℝ := fun a => ∫ x : ℝ, stdNormalPDF x * stdNormalCDF (a + β * x)
  let R : ℝ → ℝ := fun a => stdNormalCDF (a / √(1 + β ^ 2))
  let D : ℝ → ℝ := fun a => (1 / √(1 + β ^ 2)) * stdNormalPDF (a / √(1 + β ^ 2))
  have hL : ∀ a₀, HasDerivAt L (D a₀) a₀ := fun a₀ => by
    let F : ℝ → ℝ → ℝ := fun a x => stdNormalPDF x * stdNormalCDF (a + β * x)
    let F' : ℝ → ℝ → ℝ := fun a x => stdNormalPDF x * stdNormalPDF (a + β * x)
    have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (F a) volume := by
      filter_upwards with a
      exact (continuous_pdf.mul (continuous_cdf.comp (continuous_const.add
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
    have hF_int : Integrable (F a₀) volume :=
      integrable_pdf_mul_bdd (continuous_cdf.comp (continuous_const.add
        (continuous_const.mul continuous_id))) 1 fun x => by
          rw [abs_of_nonneg (cdf_nonneg _)]; exact cdf_le_one _
    have hF'_meas : AEStronglyMeasurable (F' a₀) volume :=
      (continuous_pdf.mul (continuous_pdf.comp (continuous_const.add
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
    have h_bound : ∀ᵐ x ∂volume, ∀ a ∈ Metric.ball a₀ 1,
        ‖F' a x‖ ≤ (√(2 * π))⁻¹ * stdNormalPDF x := by
      filter_upwards with x a _
      rw [show F' a x = stdNormalPDF x * stdNormalPDF (a + β * x) from rfl,
        Real.norm_of_nonneg (mul_nonneg (pdf_nonneg _) (pdf_nonneg _)), mul_comm (√(2 * π))⁻¹]
      exact mul_le_mul_of_nonneg_left (pdf_le _) (pdf_nonneg _)
    have h_diff : ∀ᵐ x ∂volume, ∀ a ∈ Metric.ball a₀ 1,
        HasDerivAt (fun t => F t x) (F' a x) a := by
      filter_upwards with x a _
      have hd := (hasDerivAt_cdf (a + β * x)).comp a ((hasDerivAt_id a).add_const (β * x))
      simpa [F, F'] using hd.const_mul (stdNormalPDF x)
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (integrable_pdf.const_mul _) h_diff).2
    simpa only [D, ← integral_pdf_mul_pdf_affine a₀ β] using hleib
  have hR : ∀ a₀, HasDerivAt R (D a₀) a₀ := fun a₀ => by
    have hd := (hasDerivAt_cdf (a₀ / √(1 + β ^ 2))).comp a₀
      ((hasDerivAt_id a₀).div_const √(1 + β ^ 2))
    exact hd.congr_deriv (by dsimp only [D]; ring)
  have h0 : L 0 = R 0 := by
    have hneg : L 0 = ∫ x : ℝ, stdNormalPDF x * stdNormalCDF (-(β * x)) := by
      simp only [L, zero_add]
      rw [← integral_neg_eq_self]
      congr 1
      ext x
      rw [pdf_neg, mul_neg]
    have hi : Integrable (fun x : ℝ => stdNormalPDF x * stdNormalCDF (β * x)) :=
      integrable_pdf_mul_bdd (continuous_cdf.comp (continuous_const.mul continuous_id)) 1 fun x => by
        rw [abs_of_nonneg (cdf_nonneg _)]; exact cdf_le_one _
    have hi' : Integrable (fun x : ℝ => stdNormalPDF x * stdNormalCDF (-(β * x))) :=
      integrable_pdf_mul_bdd (continuous_cdf.comp (continuous_const.mul continuous_id).neg) 1 fun x => by
        rw [abs_of_nonneg (cdf_nonneg _)]; exact cdf_le_one _
    have hsum : (∫ x : ℝ, stdNormalPDF x * stdNormalCDF (β * x)) +
        (∫ x : ℝ, stdNormalPDF x * stdNormalCDF (-(β * x))) = 1 := by
      rw [← integral_add hi hi']
      have heq : (fun x : ℝ => stdNormalPDF x * stdNormalCDF (β * x) +
          stdNormalPDF x * stdNormalCDF (-(β * x))) = stdNormalPDF := by
        ext x
        rw [← mul_add, add_comm (stdNormalCDF (β * x)), cdf_neg_add (β * x), mul_one]
      rw [heq, integral_pdf]
    have hl0 : L 0 = 1 / 2 := by
      have hL0 : L 0 = ∫ x : ℝ, stdNormalPDF x * stdNormalCDF (β * x) := by
        simp [L]
      linarith
    simp only [R, zero_div, cdf_zero, hl0]
  exact eq_of_hasDerivAt_eq hL hR h0 α

private lemma arcsin_sq_div_eq_pi_div_two_sub_two_arctan (b : ℝ) :
    arcsin (b ^ 2 / (1 + b ^ 2)) = π / 2 - 2 * arctan (1 / √(1 + 2 * b ^ 2)) := by
  let θ := arctan (1 / √(1 + 2 * b ^ 2))
  have hpos_arg : 0 < 1 / √(1 + 2 * b ^ 2) := by positivity
  have hθ_pos : 0 < θ := arctan_pos.mpr hpos_arg
  have hθ_lt : θ < π / 2 := arctan_lt_pi_div_two _
  have hmem1 : b ^ 2 / (1 + b ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hpos : 0 < 1 + b ^ 2 := by positivity
    constructor
    · have : 0 ≤ b ^ 2 / (1 + b ^ 2) := by positivity
      linarith
    · exact (div_le_one hpos).mpr (by linarith)
  have hmem2 : π / 2 - 2 * θ ∈ Set.Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith
  have hsin1 : sin (arcsin (b ^ 2 / (1 + b ^ 2))) = b ^ 2 / (1 + b ^ 2) :=
    sin_arcsin (hmem1.1) (hmem1.2)
  have hsin2 : sin (π / 2 - 2 * θ) = b ^ 2 / (1 + b ^ 2) := by
    rw [sin_pi_div_two_sub, cos_two_mul', sin_arctan, cos_arctan]
    simp only [div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hne1 : 1 + 2 * b ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + b ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring
  exact injOn_sin (arcsin_mem_Icc _) hmem2 (hsin1.trans hsin2.symm)

private lemma general_sq_integral (a b : ℝ) :
    ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (a + b * x)) ^ 2 =
      stdNormalCDF (a / √(1 + b ^ 2)) -
        2 * owenT (a / √(1 + b ^ 2)) (1 / √(1 + 2 * b ^ 2)) := by
  let L : ℝ → ℝ := fun s => ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (s + b * x)) ^ 2
  let R : ℝ → ℝ := fun s =>
    stdNormalCDF (s / √(1 + b ^ 2)) -
      2 * owenT (s / √(1 + b ^ 2)) (1 / √(1 + 2 * b ^ 2))
  let D : ℝ → ℝ := fun s =>
    (2 / √(1 + b ^ 2)) * stdNormalPDF (s / √(1 + b ^ 2)) *
      stdNormalCDF (s / (√(1 + b ^ 2) * √(1 + 2 * b ^ 2)))
  have hL : ∀ s₀, HasDerivAt L (D s₀) s₀ := fun s₀ => by
    let F : ℝ → ℝ → ℝ := fun s x => stdNormalPDF x * (stdNormalCDF (s + b * x)) ^ 2
    let F' : ℝ → ℝ → ℝ := fun s x => 2 * stdNormalPDF x * stdNormalPDF (s + b * x) * stdNormalCDF (s + b * x)
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume := by
      filter_upwards with s
      exact (continuous_pdf.mul ((continuous_cdf.comp (continuous_const.add
        (continuous_const.mul continuous_id))).pow 2)).aestronglyMeasurable
    have hF_int : Integrable (F s₀) volume :=
      integrable_pdf_mul_bdd ((continuous_cdf.comp (continuous_const.add
        (continuous_const.mul continuous_id))).pow 2) 1 fun x => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (cdf_nonneg _) (cdf_le_one _)
    have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
      (((continuous_const.mul continuous_pdf).mul
        (continuous_pdf.comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
          (continuous_cdf.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball s₀ 1,
        ‖F' s x‖ ≤ (2 * (√(2 * π))⁻¹) * stdNormalPDF x := by
      filter_upwards with x s _
      rw [show F' s x = stdNormalPDF x * (2 * stdNormalPDF (s + b * x) * stdNormalCDF (s + b * x))
        by simp only [F']; ring, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pdf_nonneg x),
        mul_comm (2 * (√(2 * π))⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (pdf_nonneg x)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (pdf_nonneg _), abs_of_nonneg (cdf_nonneg _)]
      have hp := pdf_le (s + b * x)
      have hc := cdf_le_one (s + b * x)
      nlinarith [pdf_nonneg (s + b * x), cdf_nonneg (s + b * x)]
    have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt (fun t => F t x) (F' s x) s := by
      filter_upwards with x s _
      have hd := (hasDerivAt_cdf (s + b * x)).comp s ((hasDerivAt_id s).add_const (b * x))
      have hsq := (hd.mul hd).const_mul (stdNormalPDF x)
      have hFeq : (fun t => F t x) =
          fun t => stdNormalPDF x * (stdNormalCDF (t + b * x) * stdNormalCDF (t + b * x)) := by
        ext t; simp only [F, sq]
      rw [hFeq]
      exact hsq.congr_deriv (by simp only [F', Function.comp_apply, id_eq]; ring)
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (integrable_pdf.const_mul _) h_diff).2
    have hval : ∫ x : ℝ, F' s₀ x = D s₀ := by
      have hrew : (fun x : ℝ => F' s₀ x) = fun x =>
          (2 / √(1 + b ^ 2)) * stdNormalPDF (s₀ / √(1 + b ^ 2)) *
            (√(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2))) *
              stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) *
                (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2))))) := by
        ext x
        have harg : s₀ + b * x =
            s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) *
              (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2))) := by
          have hpos : 0 < 1 + b ^ 2 := by positivity
          have hne : √(1 + b ^ 2) ≠ 0 := by positivity
          field_simp [hpos.ne', hne]
          ring
        calc
          F' s₀ x = 2 * (stdNormalPDF x * stdNormalPDF (s₀ + b * x)) * stdNormalCDF (s₀ + b * x) := by
            simp only [F']; ring
          _ = 2 * ((1 / √(1 + b ^ 2)) * stdNormalPDF (s₀ / √(1 + b ^ 2)) *
                (√(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2))))) *
                stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) *
                  (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2)))) := by
                rw [pdf_mul_pdf_affine_eq s₀ b x, harg]
          _ = _ := by ring
      rw [hrew, integral_const_mul]
      have hpos : 0 < √(1 + b ^ 2) := by positivity
      have hshift : ∫ x : ℝ, √(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2))) *
            stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) *
              (√(1 + b ^ 2) * (x + s₀ * b / (1 + b ^ 2)))) =
          ∫ x : ℝ, √(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * x) *
            stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * (√(1 + b ^ 2) * x)) :=
        integral_add_right_eq_self (fun x =>
          √(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * x) *
            stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * (√(1 + b ^ 2) * x))) _
      have hscale : ∫ x : ℝ, √(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * x) *
            stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * (√(1 + b ^ 2) * x)) =
          ∫ u : ℝ, stdNormalPDF u * stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * u) := by
        have hm : (fun x : ℝ => √(1 + b ^ 2) * stdNormalPDF (√(1 + b ^ 2) * x) *
            stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * (√(1 + b ^ 2) * x))) =
            fun x => √(1 + b ^ 2) * (stdNormalPDF (√(1 + b ^ 2) * x) *
              stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * (√(1 + b ^ 2) * x))) := by
          ext x; ring
        rw [hm, integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left
          (fun u => stdNormalPDF u * stdNormalCDF (s₀ / (1 + b ^ 2) + (b / √(1 + b ^ 2)) * u))
          √(1 + b ^ 2), smul_eq_mul, abs_inv, abs_of_pos hpos]
        field_simp [hpos.ne']
      rw [hshift, hscale, linear_normal_integral]
      have hden : √(1 + (b / √(1 + b ^ 2)) ^ 2) = √(1 + 2 * b ^ 2) / √(1 + b ^ 2) := by
        have hid : 1 + (b / √(1 + b ^ 2)) ^ 2 = (1 + 2 * b ^ 2) / (1 + b ^ 2) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [show 1 + b ^ 2 ≠ 0 by positivity]
          ring
        rw [hid, Real.sqrt_div (by positivity)]
      have harg_eq : (s₀ / (1 + b ^ 2)) / √(1 + (b / √(1 + b ^ 2)) ^ 2) =
          s₀ / (√(1 + b ^ 2) * √(1 + 2 * b ^ 2)) := by
        rw [hden]
        have hne1 : √(1 + b ^ 2) ≠ 0 := by positivity
        have hne2 : √(1 + 2 * b ^ 2) ≠ 0 := by positivity
        field_simp [show 1 + b ^ 2 ≠ 0 by positivity, hne1, hne2]
        rw [Real.sq_sqrt (by positivity)]
      rw [harg_eq]
    rwa [hval] at hleib
  have hR : ∀ s₀, HasDerivAt R (D s₀) s₀ := fun s₀ => by
    have hlin : HasDerivAt (fun s : ℝ => s / √(1 + b ^ 2)) (1 / √(1 + b ^ 2)) s₀ := by
      simpa using (hasDerivAt_id s₀).div_const √(1 + b ^ 2)
    have h1 := (hasDerivAt_cdf (s₀ / √(1 + b ^ 2))).comp s₀ hlin
    have h2 := ((hasDerivAt_owenT_left (s₀ / √(1 + b ^ 2)) (1 / √(1 + 2 * b ^ 2))).comp s₀ hlin).const_mul 2
    refine (h1.sub h2).congr_deriv ?_
    have harg : (1 / √(1 + 2 * b ^ 2)) * (s₀ / √(1 + b ^ 2)) =
        s₀ / (√(1 + b ^ 2) * √(1 + 2 * b ^ 2)) := by
      ring
    rw [harg]
    dsimp only [D]
    ring
  have h0 : L 0 = R 0 := by
    simp only [L, R, zero_add, zero_div, cdf_zero, owenT_zero]
    rw [centered_sq_integral b, arcsin_sq_div_eq_pi_div_two_sub_two_arctan b]
    field_simp [pi_ne_zero]
    ring
  exact eq_of_hasDerivAt_eq hL hR h0 a

end OMA.P_mo_67043

theorem OMA.solution : type_of% @OMA.S_mo_67043.main :=
  ⟨OMA.P_mo_67043.general_sq_integral,
   OMA.P_mo_67043.centered_sq_integral,
   OMA.P_mo_67043.aux_integral⟩
