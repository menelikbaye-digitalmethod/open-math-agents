import OMAStatements.S_mo_397615
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace OMA.P_mo_397615

open OMA.S_mo_397615

/-! ### Section 1: Basic properties of `gaussianReal 0 1` and `gaussCDF` -/

private instance instProbGaussPi (n : ℕ) : IsProbabilityMeasure (gaussPi n) := by
  unfold gaussPi; infer_instance

private instance instProbGaussPiD (n d : ℕ) : IsProbabilityMeasure (gaussPiD n d) := by
  unfold gaussPiD; infer_instance

private lemma measurable_toLp2 (d : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable

private instance instProbGaussD (d : ℕ) : IsProbabilityMeasure (gaussD d) := by
  unfold gaussD
  exact Measure.isProbabilityMeasure_map (measurable_toLp2 d).aemeasurable

private lemma gaussCDF_nonneg (t : ℝ) : 0 ≤ gaussCDF t :=
  ENNReal.toReal_nonneg

private lemma gaussCDF_le_one (t : ℝ) : gaussCDF t ≤ 1 := by
  unfold gaussCDF
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma gaussCDF_mono : Monotone gaussCDF := by
  intro a b hab
  unfold gaussCDF
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))

private lemma measurable_gaussCDF : Measurable gaussCDF :=
  gaussCDF_mono.measurable

private lemma gaussCDF_eq_integral (t : ℝ) :
    gaussCDF t = ∫ u in Set.Iic t, gaussianPDFReal 0 1 u := by
  unfold gaussCDF
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic t)]
  rw [ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic (fun u _ => gaussianPDFReal_nonneg 0 1 u)

private lemma one_sub_gaussCDF_eq_toReal_Ioi (t : ℝ) :
    1 - gaussCDF t = (gaussianReal 0 1 (Set.Ioi t)).toReal := by
  unfold gaussCDF
  have hcompl : (Set.Iic t)ᶜ = Set.Ioi t := Set.compl_Iic
  rw [← hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  rw [ENNReal.toReal_sub_of_le (by simpa using prob_le_one) ENNReal.one_ne_top]
  simp

private lemma one_sub_gaussCDF_eq_toReal_Ici (t : ℝ) :
    1 - gaussCDF t = (gaussianReal 0 1 (Set.Ici t)).toReal := by
  rw [one_sub_gaussCDF_eq_toReal_Ioi]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : Set.Ici t = {t} ∪ Set.Ioi t := by
    ext x; simp [le_iff_eq_or_lt]
  rw [hset, measure_union (by simp) measurableSet_Ioi, measure_singleton, zero_add]

private lemma gaussCDF_eq_toReal_Iio (t : ℝ) :
    gaussCDF t = (gaussianReal 0 1 (Set.Iio t)).toReal := by
  unfold gaussCDF
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : Set.Iic t = Set.Iio t ∪ {t} := by
    ext x; simp [le_iff_lt_or_eq]
  rw [hset, measure_union (by simp) (measurableSet_singleton t), measure_singleton, add_zero]

private lemma one_sub_gaussCDF_eq_integral (t : ℝ) :
    1 - gaussCDF t = ∫ u in Set.Ioi t, gaussianPDFReal 0 1 u := by
  rw [one_sub_gaussCDF_eq_toReal_Ioi, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi t)]
  rw [ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioi (fun u _ => gaussianPDFReal_nonneg 0 1 u)

private lemma gaussCDF_neg (t : ℝ) : gaussCDF (-t) = 1 - gaussCDF t := by
  rw [one_sub_gaussCDF_eq_toReal_Ici]
  unfold gaussCDF
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  conv_lhs => rw [← hmap]
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  congr 2
  ext x
  simp

private lemma gaussCDF_zero : gaussCDF 0 = 1 / 2 := by
  have h := gaussCDF_neg 0
  simp only [neg_zero] at h
  linarith

private lemma gaussianPDFReal_std (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma gaussCDF_tail_bound {t : ℝ} (ht : 1 ≤ t) :
    1 - gaussCDF t ≤ Real.exp (-t ^ 2 / 2) := by
  rw [one_sub_gaussCDF_eq_integral]
  have hderiv : ∀ u ∈ Set.Ici t,
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      have hp := ((hasDerivAt_pow 2 u).neg).div_const 2
      have hval : -((2 : ℕ) * u ^ (2 - 1)) / 2 = -u := by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
        ring
      rw [hval] at hp
      exact hp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
        (Real.exp (-u ^ 2 / 2) * (-u)) u := h1.exp
    have h3 := h2.neg
    have hval2 : -(Real.exp (-u ^ 2 / 2) * (-u)) = u * Real.exp (-u ^ 2 / 2) := by ring
    rw [hval2] at h3
    exact h3
  have hnonneg : ∀ u ∈ Set.Ioi t, 0 ≤ u * Real.exp (-u ^ 2 / 2) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by linarith) (le_of_lt hu)
    exact mul_nonneg hu0 (Real.exp_nonneg _)
  have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have h2 : Filter.Tendsto (fun x : ℝ => -(x ^ 2)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp h1
      have h3 : Filter.Tendsto (fun x : ℝ => (-(x ^ 2)) * (1 / 2 : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.atBot_mul_const (by norm_num) h2
      refine h3.congr (fun x => by ring)
    have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using hexp.neg
  have hint_rhs : IntegrableOn (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) (Set.Ioi t) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hint_val : ∫ u in Set.Ioi t, u * Real.exp (-u ^ 2 / 2) = Real.exp (-t ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    ring
  rw [← hint_val]
  refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_rhs
    measurableSet_Ioi ?_
  intro u hu
  rw [gaussianPDFReal_std]
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hsqrt
  have hu1 : 1 ≤ u := le_trans ht (le_of_lt hu)
  exact mul_le_mul_of_nonneg_right (le_trans hinv hu1) (Real.exp_nonneg _)

private lemma gaussCDF_mid_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    1 / 4 ≤ gaussCDF t ∧ gaussCDF t ≤ 3 / 4 := by
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  have hdiff : gaussCDF 0 - gaussCDF (-1 / 2) ≤ 1 / 4 := by
    rw [gaussCDF_eq_integral 0, gaussCDF_eq_integral (-1 / 2)]
    have hsub : Set.Iic (0 : ℝ) = Set.Iic (-1 / 2 : ℝ) ∪ Set.Ioc (-1 / 2 : ℝ) 0 := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ -1 / 2; exact Or.inl h; exact Or.inr ⟨lt_of_not_ge h, hx⟩
      · rintro (h | ⟨_, h⟩); linarith; exact h
    have hdisj : Disjoint (Set.Iic (-1 / 2 : ℝ)) (Set.Ioc (-1 / 2 : ℝ) 0) :=
      Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx1 hx2.1)
    rw [hsub, setIntegral_union hdisj measurableSet_Ioc
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
    simp only [add_sub_cancel_left]
    have hmono : ∫ u in Set.Ioc (-1 / 2 : ℝ) 0, gaussianPDFReal 0 1 u ≤
        ∫ _ in Set.Ioc (-1 / 2 : ℝ) 0, (1 / 2 : ℝ) := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc ?_
      intro u _
      rw [gaussianPDFReal_std]
      have hexp : Real.exp (-u ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 1 / 2 := by linarith
    calc ∫ u in Set.Ioc (-1 / 2 : ℝ) 0, gaussianPDFReal 0 1 u
        ≤ ∫ _ in Set.Ioc (-1 / 2 : ℝ) 0, (1 / 2 : ℝ) := hmono
      _ = 1 / 4 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
          norm_num
  have hlow : 1 / 4 ≤ gaussCDF (-1 / 2) := by
    linarith [gaussCDF_zero, hdiff]
  have hhigh : gaussCDF (1 / 2) ≤ 3 / 4 := by
    have hsym := gaussCDF_neg (1 / 2)
    have heq : -(1 / 2 : ℝ) = -1 / 2 := by ring
    rw [heq] at hsym
    linarith
  exact ⟨le_trans hlow (gaussCDF_mono ht.1), le_trans (gaussCDF_mono ht.2) hhigh⟩

private lemma sqrt_gaussCDF_le_dom (t : ℝ) :
    Real.sqrt (gaussCDF t * (1 - gaussCDF t)) ≤
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t + Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
    have h1 : gaussCDF t * (1 - gaussCDF t) ≤ 1 := by
      nlinarith [gaussCDF_nonneg t, gaussCDF_le_one t]
    have h2 : Real.sqrt (gaussCDF t * (1 - gaussCDF t)) ≤ 1 := by
      calc Real.sqrt (gaussCDF t * (1 - gaussCDF t))
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    linarith [Real.exp_nonneg (-(1 / 4 : ℝ) * t ^ 2)]
  · rw [Set.indicator_of_notMem ht, zero_add]
    have hgt : 1 ≤ t ∨ 1 ≤ -t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · right; linarith
      · left; linarith
    have hexp_eq : Real.sqrt (Real.exp (-t ^ 2 / 2)) = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [← Real.exp_half]
      congr 1; ring
    rcases hgt with ht1 | ht1
    · calc Real.sqrt (gaussCDF t * (1 - gaussCDF t))
          ≤ Real.sqrt (1 * (1 - gaussCDF t)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (gaussCDF_le_one t)
              (by linarith [gaussCDF_le_one t]))
        _ = Real.sqrt (1 - gaussCDF t) := by rw [one_mul]
        _ ≤ Real.sqrt (Real.exp (-t ^ 2 / 2)) := Real.sqrt_le_sqrt (gaussCDF_tail_bound ht1)
        _ = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := hexp_eq
    · have hprod : gaussCDF t * (1 - gaussCDF t) = (1 - gaussCDF (-t)) * gaussCDF (-t) := by
        have h := gaussCDF_neg (-t)
        simp only [neg_neg] at h
        rw [h]; ring
      rw [hprod]
      calc Real.sqrt ((1 - gaussCDF (-t)) * gaussCDF (-t))
          ≤ Real.sqrt ((1 - gaussCDF (-t)) * 1) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (gaussCDF_le_one (-t))
              (by linarith [gaussCDF_le_one (-t)]))
        _ = Real.sqrt (1 - gaussCDF (-t)) := by rw [mul_one]
        _ ≤ Real.sqrt (Real.exp (-(-t) ^ 2 / 2)) := Real.sqrt_le_sqrt (gaussCDF_tail_bound ht1)
        _ = Real.sqrt (Real.exp (-t ^ 2 / 2)) := by congr 2; ring
        _ = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := hexp_eq

private lemma integrable_sqrt_gaussCDF :
    Integrable (fun t => Real.sqrt (gaussCDF t * (1 - gaussCDF t))) volume := by
  have hdom : Integrable
      (fun t => (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
        Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume := by
    refine Integrable.add ?_ (integrable_exp_neg_mul_sq (by norm_num))
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hmeas : AEStronglyMeasurable (fun t => Real.sqrt (gaussCDF t * (1 - gaussCDF t))) volume :=
    ((measurable_gaussCDF.mul (measurable_const.sub measurable_gaussCDF)).sqrt).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_gaussCDF_le_dom t

private lemma integral_sqrt_gaussCDF_pos :
    0 < ∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t)) := by
  have hset : ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), Real.sqrt (gaussCDF t * (1 - gaussCDF t)) ≤
      ∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t)) :=
    setIntegral_le_integral integrable_sqrt_gaussCDF
      (Filter.Eventually.of_forall fun t => Real.sqrt_nonneg _)
  have hlow : (3 / 8 : ℝ) ≤
      ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), Real.sqrt (gaussCDF t * (1 - gaussCDF t)) := by
    have hconst : ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (3 / 8 : ℝ) = 3 / 8 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
      norm_num
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      integrable_sqrt_gaussCDF.integrableOn measurableSet_Icc ?_
    intro t ht
    obtain ⟨h1, h2⟩ := gaussCDF_mid_bounds ht
    have hprod : (3 / 8 : ℝ) ^ 2 ≤ gaussCDF t * (1 - gaussCDF t) := by nlinarith
    calc (3 / 8 : ℝ) = Real.sqrt ((3 / 8 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (gaussCDF t * (1 - gaussCDF t)) := Real.sqrt_le_sqrt hprod
  linarith

private lemma integral_sqrt_gaussCDF_le :
    (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) ≤ 2 + 2 * Real.sqrt Real.pi := by
  have hind : Integrable (fun t => (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hexp : Integrable (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  calc ∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))
      ≤ ∫ t : ℝ, ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
          Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
        integral_mono integrable_sqrt_gaussCDF (hind.add hexp) sqrt_gaussCDF_le_dom
    _ = (∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) +
          (∫ t : ℝ, Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := integral_add hind hexp
    _ = 2 + 2 * Real.sqrt Real.pi := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc, integral_gaussian (1 / 4 : ℝ)]
        have h4 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
        rw [h4, Real.sqrt_mul (by norm_num)]
        have hs4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hvol : max ((1 : ℝ) - (-1 : ℝ)) 0 * 1 = 2 := by norm_num
        rw [hs4, hvol]

/-! ### Section 2: Part 1 — Kantorovich–Rubinstein Duality in 1D -/

private lemma integrableOn_one_sub_gaussCDF_Ioi :
    IntegrableOn (fun t => 1 - gaussCDF t) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn
      (fun t => (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
        Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Set.Ioi 0) volume := by
    refine IntegrableOn.add ?_ (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn
  refine hdom.mono' ((measurable_const.sub measurable_gaussCDF).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (by linarith [gaussCDF_le_one t])]
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht, ht1⟩
    rw [Set.indicator_of_mem hmem]
    linarith [gaussCDF_nonneg t, Real.exp_nonneg (-(1 / 2 : ℝ) * t ^ 2)]
  · push Not at ht1
    have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun h => not_lt_of_ge h.2 ht1
    rw [Set.indicator_of_notMem hnot, zero_add]
    have h := gaussCDF_tail_bound (le_of_lt ht1)
    convert h using 2
    ring

private lemma integrableOn_gaussCDF_Iic :
    IntegrableOn gaussCDF (Set.Iic 0) volume := by
  have hdom : IntegrableOn
      (fun t => (Set.Icc (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ)) t +
        Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Set.Iic 0) volume := by
    refine IntegrableOn.add ?_ (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn
  refine hdom.mono' measurable_gaussCDF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Real.norm_of_nonneg (gaussCDF_nonneg t)]
  by_cases ht1 : -1 ≤ t
  · have hmem : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨ht1, ht⟩
    rw [Set.indicator_of_mem hmem]
    linarith [gaussCDF_le_one t, Real.exp_nonneg (-(1 / 2 : ℝ) * t ^ 2)]
  · push Not at ht1
    have hnot : t ∉ Set.Icc (-1 : ℝ) 0 := fun h => not_lt_of_ge h.1 ht1
    rw [Set.indicator_of_notMem hnot, zero_add]
    have hsym : gaussCDF t = 1 - gaussCDF (-t) := by
      have := gaussCDF_neg (-t); simpa using this
    rw [hsym]
    have h := gaussCDF_tail_bound (t := -t) (by linarith)
    convert h using 2
    ring

private lemma measurable_empCDF {n : ℕ} (x : Fin n → ℝ) : Measurable (empCDF x) := by
  unfold empCDF
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
  exact measurable_const.ite (measurableSet_Ici (a := x i)) measurable_const

private lemma empCDF_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : 0 ≤ empCDF x t := by
  unfold empCDF
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> norm_num

private lemma empCDF_le_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) : empCDF x t ≤ 1 := by
  unfold empCDF
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum : (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) ≤ (n : ℝ) := by
    calc (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = (n : ℝ) := by simp
  calc (1 / (n : ℝ)) * (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0)
      ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel (ne_of_gt hn')

private lemma integrableOn_one_sub_indicator_Ioi (y : ℝ) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) - if y ≤ t then (1 : ℝ) else 0) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => (Set.Ioc (0 : ℝ) y).indicator (fun _ => (1 : ℝ)) t)
      (Set.Ioi 0) volume :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (1 : ℝ) - if y ≤ t then (1 : ℝ) else 0) (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub (measurable_const.ite measurableSet_Ici measurable_const)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases hy : y ≤ t
  · simp only [hy, ↓reduceIte, sub_self, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · push Not at hy
    have hmem : t ∈ Set.Ioc (0 : ℝ) y := ⟨ht, le_of_lt hy⟩
    simp [not_le.mpr hy, Set.indicator_of_mem hmem]

private lemma integrableOn_indicator_Iic (y : ℝ) :
    IntegrableOn (fun t : ℝ => if y ≤ t then (1 : ℝ) else 0) (Set.Iic 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => (Set.Icc y (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t)
      (Set.Iic 0) volume :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => if y ≤ t then (1 : ℝ) else 0) (volume.restrict (Set.Iic 0)) :=
    (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  by_cases hy : y ≤ t
  · have hmem : t ∈ Set.Icc y (0 : ℝ) := ⟨hy, ht⟩
    simp [hy, Set.indicator_of_mem hmem]
  · simp only [hy, ↓reduceIte, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t

private lemma integrableOn_one_sub_empCDF_Ioi {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    IntegrableOn (fun t => 1 - empCDF x t) (Set.Ioi 0) volume := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have heq : (fun t => 1 - empCDF x t) =
      fun t => (1 / (n : ℝ)) * ∑ i : Fin n, ((1 : ℝ) - if x i ≤ t then (1 : ℝ) else 0) := by
    ext t
    unfold empCDF
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrableOn_one_sub_indicator_Ioi (x i)).const_mul (1 / (n : ℝ))

private lemma integrableOn_empCDF_Iic {n : ℕ} (x : Fin n → ℝ) :
    IntegrableOn (empCDF x) (Set.Iic 0) volume := by
  unfold empCDF
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrableOn_indicator_Iic (x i)).const_mul (1 / (n : ℝ))

private lemma integrable_empCDF_sub_gaussCDF {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    Integrable (fun t => |empCDF x t - gaussCDF t|) volume := by
  have hIoi : IntegrableOn (fun t => |empCDF x t - gaussCDF t|) (Set.Ioi 0) volume := by
    have hdom := (integrableOn_one_sub_empCDF_Ioi hn x).add integrableOn_one_sub_gaussCDF_Ioi
    refine hdom.mono' ((measurable_empCDF x).sub measurable_gaussCDF).abs.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 : 0 ≤ 1 - empCDF x t := by linarith [empCDF_le_one hn x t]
    have h2 : 0 ≤ 1 - gaussCDF t := by linarith [gaussCDF_le_one t]
    have heq : empCDF x t - gaussCDF t = (1 - gaussCDF t) - (1 - empCDF x t) := by ring
    rw [heq]
    calc |(1 - gaussCDF t) - (1 - empCDF x t)|
        ≤ |1 - gaussCDF t| + |1 - empCDF x t| := abs_sub _ _
      _ = (1 - gaussCDF t) + (1 - empCDF x t) := by rw [abs_of_nonneg h2, abs_of_nonneg h1]
      _ = (1 - empCDF x t) + (1 - gaussCDF t) := add_comm _ _
  have hIic : IntegrableOn (fun t => |empCDF x t - gaussCDF t|) (Set.Iic 0) volume := by
    have hdom := (integrableOn_empCDF_Iic x).add integrableOn_gaussCDF_Iic
    refine hdom.mono' ((measurable_empCDF x).sub measurable_gaussCDF).abs.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |empCDF x t - gaussCDF t|
        ≤ |empCDF x t| + |gaussCDF t| := abs_sub _ _
      _ = empCDF x t + gaussCDF t := by
          rw [abs_of_nonneg (empCDF_nonneg x t), abs_of_nonneg (gaussCDF_nonneg t)]
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
    ext t; simp
  rw [huniv]
  exact hIic.union hIoi

private lemma intervalIntegral_eq_Ioi_sub_Iic {g : ℝ → ℝ} (y : ℝ) :
    (∫ t in (0 : ℝ)..y, g t) =
      (∫ t in Set.Ioi (0 : ℝ), if t ≤ y then g t else 0) -
      (∫ t in Set.Iic (0 : ℝ), if y < t then g t else 0) := by
  have h1 : (∫ t in Set.Ioi (0 : ℝ), if t ≤ y then g t else 0) = ∫ t in Set.Ioc 0 y, g t := by
    have hfun : (fun t => if t ≤ y then g t else 0) = (Set.Iic y).indicator g := by
      ext t; simp [Set.indicator]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Iic y = Set.Ioc (0 : ℝ) y := rfl
    rw [hfun, setIntegral_indicator measurableSet_Iic, hset]
  have h2 : (∫ t in Set.Iic (0 : ℝ), if y < t then g t else 0) = ∫ t in Set.Ioc y 0, g t := by
    have hfun : (fun t => if y < t then g t else 0) = (Set.Ioi y).indicator g := by
      ext t; simp [Set.indicator]
    have hset : Set.Iic (0 : ℝ) ∩ Set.Ioi y = Set.Ioc y (0 : ℝ) := by
      ext t; simp [Set.Ioc, and_comm]
    rw [hfun, setIntegral_indicator measurableSet_Ioi, hset]
  rw [h1, h2]
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy, Set.Ioc_eq_empty (not_lt.mpr hy), setIntegral_empty,
      sub_zero]
  · rw [intervalIntegral.integral_of_ge hy, Set.Ioc_eq_empty (not_lt.mpr hy), setIntegral_empty,
      zero_sub]

private lemma integrable_id_gaussianReal :
    Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

private lemma kr_integral_identity {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_le : ∀ t, |g t| ≤ 1) :
    (1 / (n : ℝ)) * (∑ i : Fin n, ∫ t in (0 : ℝ)..x i, g t) -
      ∫ y, (∫ t in (0 : ℝ)..y, g t) ∂gaussianReal 0 1 =
      ∫ t : ℝ, g t * (gaussCDF t - empCDF x t) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  -- Step A: Empirical sum representation
  have hemp_pt : ∀ y : ℝ,
      (∫ t in (0 : ℝ)..y, g t) =
        (∫ t in Set.Ioi (0 : ℝ), g t * (1 - if y ≤ t then (1 : ℝ) else 0)) -
        (∫ t in Set.Iic (0 : ℝ), g t * (if y ≤ t then (1 : ℝ) else 0)) := by
    intro y
    rw [intervalIntegral_eq_Ioi_sub_Iic y]
    congr 1
    · refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hne : ∀ᵐ t ∂volume, t ≠ y := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t hty _
      by_cases hy : y ≤ t
      · have hlt : y < t := lt_of_le_of_ne hy hty.symm
        simp [hy, not_le.mpr hlt]
      · push Not at hy
        simp [le_of_lt hy, not_le.mpr hy]
    · refine setIntegral_congr_ae measurableSet_Iic ?_
      have hne : ∀ᵐ t ∂volume, t ≠ y := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t hty _
      by_cases hy : y ≤ t
      · have hlt : y < t := lt_of_le_of_ne hy hty.symm
        simp [hy, hlt]
      · push Not at hy
        simp [not_lt.mpr (le_of_lt hy), not_le.mpr hy]
  have hint_g_Ioi : ∀ y : ℝ,
      IntegrableOn (fun t => g t * (1 - if y ≤ t then (1 : ℝ) else 0)) (Set.Ioi 0) volume := by
    intro y
    refine (integrableOn_one_sub_indicator_Ioi y).mono'
      (hg_meas.mul (measurable_const.sub
        (measurable_const.ite measurableSet_Ici measurable_const))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ (1 : ℝ) - if y ≤ t then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (hg_le t)
  have hint_g_Iic : ∀ y : ℝ,
      IntegrableOn (fun t => g t * (if y ≤ t then (1 : ℝ) else 0)) (Set.Iic 0) volume := by
    intro y
    refine (integrableOn_indicator_Iic y).mono'
      (hg_meas.mul (measurable_const.ite measurableSet_Ici measurable_const)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ (if y ≤ t then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (hg_le t)
  have hemp :
      (1 / (n : ℝ)) * (∑ i : Fin n, ∫ t in (0 : ℝ)..x i, g t) =
        (∫ t in Set.Ioi (0 : ℝ), g t * (1 - empCDF x t)) -
        (∫ t in Set.Iic (0 : ℝ), g t * empCDF x t) := by
    simp_rw [hemp_pt]
    rw [Finset.sum_sub_distrib, mul_sub]
    rw [← integral_finsetSum Finset.univ (fun i _ => hint_g_Ioi (x i)),
      ← integral_finsetSum Finset.univ (fun i _ => hint_g_Iic (x i)),
      ← integral_const_mul, ← integral_const_mul]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      unfold empCDF
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    · refine setIntegral_congr_fun measurableSet_Iic (fun t _ => ?_)
      unfold empCDF
      rw [← Finset.mul_sum]
      ring
  -- Step B: Gaussian Fubini representation
  let H1 : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then g p.2 else 0
  let H2 : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then g p.2 else 0
  have hH1_meas : Measurable H1 := by
    refine (hg_meas.comp measurable_snd).ite ?_ measurable_const
    exact (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH2_meas : Measurable H2 := by
    refine (hg_meas.comp measurable_snd).ite ?_ measurable_const
    exact (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hH1_int : Integrable H1 ((gaussianReal 0 1).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hH1_meas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun y => ?_
      have hdom : IntegrableOn (fun t => (Set.Ioc (0 : ℝ) y).indicator (fun _ => (1 : ℝ)) t)
          (Set.Ioi 0) volume :=
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
      refine hdom.mono' (hH1_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      show ‖H1 (y, t)‖ ≤ _
      dsimp only [H1]
      by_cases hty : t ≤ y
      · have hmem : t ∈ Set.Ioc (0 : ℝ) y := ⟨ht, hty⟩
        rw [if_pos hty, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        exact hg_le t
      · rw [if_neg hty, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
    · refine integrable_id_gaussianReal.norm.mono'
        (hH1_meas.aestronglyMeasurable.norm.integral_prod_right') ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hdom : IntegrableOn (fun t => (Set.Ioc (0 : ℝ) y).indicator (fun _ => (1 : ℝ)) t)
          (Set.Ioi 0) volume :=
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
      have hle : ∫ t in Set.Ioi (0 : ℝ), ‖H1 (y, t)‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) y).indicator (fun _ => (1 : ℝ)) t := by
        refine setIntegral_mono_ae_restrict ?_ hdom ?_
        · refine hdom.mono' (hH1_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          dsimp only [H1]
          by_cases hty : t ≤ y
          · have hmem : t ∈ Set.Ioc (0 : ℝ) y := ⟨ht, hty⟩
            rw [if_pos hty, Set.indicator_of_mem hmem, Real.norm_eq_abs]; exact hg_le t
          · rw [if_neg hty, norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          dsimp only [H1]
          by_cases hty : t ≤ y
          · have hmem : t ∈ Set.Ioc (0 : ℝ) y := ⟨ht, hty⟩
            rw [if_pos hty, Set.indicator_of_mem hmem, Real.norm_eq_abs]; exact hg_le t
          · rw [if_neg hty, norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
      calc ∫ t in Set.Ioi (0 : ℝ), ‖H1 (y, t)‖
          ≤ ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) y).indicator (fun _ => (1 : ℝ)) t := hle
        _ = ∫ t in Set.Ioc (0 : ℝ) y, (1 : ℝ) := by
            rw [setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (fun t ht => ht.1)]
        _ = max (y - 0) 0 := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
        _ ≤ ‖y‖ := by rw [sub_zero, Real.norm_eq_abs]; exact max_le (le_abs_self y) (abs_nonneg y)
  have hH2_int : Integrable H2 ((gaussianReal 0 1).prod (volume.restrict (Set.Iic (0 : ℝ)))) := by
    rw [integrable_prod_iff hH2_meas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun y => ?_
      have hdom : IntegrableOn (fun t => (Set.Ioc y (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t)
          (Set.Iic 0) volume :=
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
      refine hdom.mono' (hH2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      show ‖H2 (y, t)‖ ≤ _
      dsimp only [H2]
      by_cases hyt : y < t
      · have hmem : t ∈ Set.Ioc y (0 : ℝ) := ⟨hyt, ht⟩
        rw [if_pos hyt, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        exact hg_le t
      · rw [if_neg hyt, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
    · refine integrable_id_gaussianReal.norm.mono'
        (hH2_meas.aestronglyMeasurable.norm.integral_prod_right') ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hdom : IntegrableOn (fun t => (Set.Ioc y (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t)
          (Set.Iic 0) volume :=
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
      have hle : ∫ t in Set.Iic (0 : ℝ), ‖H2 (y, t)‖ ≤
          ∫ t in Set.Iic (0 : ℝ), (Set.Ioc y (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
        refine setIntegral_mono_ae_restrict ?_ hdom ?_
        · refine hdom.mono' (hH2_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          dsimp only [H2]
          by_cases hyt : y < t
          · have hmem : t ∈ Set.Ioc y (0 : ℝ) := ⟨hyt, ht⟩
            rw [if_pos hyt, Set.indicator_of_mem hmem, Real.norm_eq_abs]; exact hg_le t
          · rw [if_neg hyt, norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
        · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
          dsimp only [H2]
          by_cases hyt : y < t
          · have hmem : t ∈ Set.Ioc y (0 : ℝ) := ⟨hyt, ht⟩
            rw [if_pos hyt, Set.indicator_of_mem hmem, Real.norm_eq_abs]; exact hg_le t
          · rw [if_neg hyt, norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
      calc ∫ t in Set.Iic (0 : ℝ), ‖H2 (y, t)‖
          ≤ ∫ t in Set.Iic (0 : ℝ), (Set.Ioc y (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t := hle
        _ = ∫ t in Set.Ioc y (0 : ℝ), (1 : ℝ) := by
            rw [setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (fun t ht => ht.2)]
        _ = max (0 - y) 0 := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
        _ ≤ ‖y‖ := by
            rw [zero_sub, Real.norm_eq_abs]
            exact max_le (neg_le_abs y) (abs_nonneg y)
  have hgauss :
      ∫ y, (∫ t in (0 : ℝ)..y, g t) ∂gaussianReal 0 1 =
        (∫ t in Set.Ioi (0 : ℝ), g t * (1 - gaussCDF t)) -
        (∫ t in Set.Iic (0 : ℝ), g t * gaussCDF t) := by
    simp_rw [intervalIntegral_eq_Ioi_sub_Iic]
    rw [integral_sub hH1_int.integral_prod_left hH2_int.integral_prod_left]
    congr 1
    · rw [integral_integral_swap hH1_int]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      have hfun : (fun y => H1 (y, t)) = (Set.Ici t).indicator (fun _ => g t) := by
        ext y; simp [H1, Set.indicator]
      rw [hfun, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
        Measure.real_def, ← one_sub_gaussCDF_eq_toReal_Ici, mul_comm]
    · rw [integral_integral_swap hH2_int]
      refine setIntegral_congr_fun measurableSet_Iic (fun t _ => ?_)
      have hfun : (fun y => H2 (y, t)) = (Set.Iio t).indicator (fun _ => g t) := by
        ext y; simp [H2, Set.indicator]
      rw [hfun, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
        Measure.real_def, ← gaussCDF_eq_toReal_Iio, mul_comm]
  -- Step C: Subtract and combine `Iic 0` and `Ioi 0`
  have hint_e_Ioi : IntegrableOn (fun t => g t * (1 - empCDF x t)) (Set.Ioi 0) volume := by
    refine (integrableOn_one_sub_empCDF_Ioi hn x).mono'
      (hg_meas.mul (measurable_const.sub (measurable_empCDF x))).aestronglyMeasurable ?_
    filter_upwards with t
    have hnn : 0 ≤ 1 - empCDF x t := by linarith [empCDF_le_one hn x t]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hg_le t)
  have hint_g_Ioi' : IntegrableOn (fun t => g t * (1 - gaussCDF t)) (Set.Ioi 0) volume := by
    refine integrableOn_one_sub_gaussCDF_Ioi.mono'
      (hg_meas.mul (measurable_const.sub measurable_gaussCDF)).aestronglyMeasurable ?_
    filter_upwards with t
    have hnn : 0 ≤ 1 - gaussCDF t := by linarith [gaussCDF_le_one t]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hg_le t)
  have hint_e_Iic : IntegrableOn (fun t => g t * empCDF x t) (Set.Iic 0) volume := by
    refine (integrableOn_empCDF_Iic x).mono'
      (hg_meas.mul (measurable_empCDF x)).aestronglyMeasurable ?_
    filter_upwards with t
    have hnn : 0 ≤ empCDF x t := empCDF_nonneg x t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hg_le t)
  have hint_g_Iic' : IntegrableOn (fun t => g t * gaussCDF t) (Set.Iic 0) volume := by
    refine integrableOn_gaussCDF_Iic.mono'
      (hg_meas.mul measurable_gaussCDF).aestronglyMeasurable ?_
    filter_upwards with t
    have hnn : 0 ≤ gaussCDF t := gaussCDF_nonneg t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hg_le t)
  rw [hemp, hgauss]
  have hrearr :
      ((∫ t in Set.Ioi (0 : ℝ), g t * (1 - empCDF x t)) -
        (∫ t in Set.Iic (0 : ℝ), g t * empCDF x t)) -
      ((∫ t in Set.Ioi (0 : ℝ), g t * (1 - gaussCDF t)) -
        (∫ t in Set.Iic (0 : ℝ), g t * gaussCDF t)) =
      ((∫ t in Set.Iic (0 : ℝ), g t * gaussCDF t) -
        (∫ t in Set.Iic (0 : ℝ), g t * empCDF x t)) +
      ((∫ t in Set.Ioi (0 : ℝ), g t * (1 - empCDF x t)) -
        (∫ t in Set.Ioi (0 : ℝ), g t * (1 - gaussCDF t))) := by ring
  rw [hrearr, ← integral_sub hint_g_Iic' hint_e_Iic, ← integral_sub hint_e_Ioi hint_g_Ioi']
  have hcongr1 :
      ∫ t in Set.Iic (0 : ℝ), (g t * gaussCDF t - g t * empCDF x t) =
        ∫ t in Set.Iic (0 : ℝ), g t * (gaussCDF t - empCDF x t) :=
    setIntegral_congr_fun measurableSet_Iic (fun t _ => by ring)
  have hcongr2 :
      ∫ t in Set.Ioi (0 : ℝ), (g t * (1 - empCDF x t) - g t * (1 - gaussCDF t)) =
        ∫ t in Set.Ioi (0 : ℝ), g t * (gaussCDF t - empCDF x t) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
  rw [hcongr1, hcongr2]
  have htot : Integrable (fun t => g t * (gaussCDF t - empCDF x t)) volume := by
    refine (integrable_empCDF_sub_gaussCDF hn x).mono'
      (hg_meas.mul (measurable_gaussCDF.sub (measurable_empCDF x))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg_le t)
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.Iic_disjoint_Ioi le_rfl
  rw [← setIntegral_union hdisj measurableSet_Ioi htot.integrableOn htot.integrableOn]
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t; simp
  rw [huniv, setIntegral_univ]

private lemma integrable_of_lipschitzWith_one_gauss {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f (gaussianReal 0 1) := by
  have hdom : Integrable (fun y : ℝ => |f 0| + ‖y‖) (gaussianReal 0 1) :=
    (integrable_const _).add integrable_id_gaussianReal.norm
  refine hdom.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hlip : |f y - f 0| ≤ |y| := by
    have := hf.dist_le_mul y 0
    simpa [Real.dist_eq] using this
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |f y| = |(f y - f 0) + f 0| := by ring_nf
    _ ≤ |f y - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + |y| := by linarith

private lemma kr_upper_bound {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1| ≤ W1emp x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hshift :
      (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1 =
      (1 / (n : ℝ)) * (∑ i : Fin n, (f (x i) - f 0)) -
        ∫ y, (f y - f 0) ∂gaussianReal 0 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub,
      integral_sub (integrable_of_lipschitzWith_one_gauss hf) (integrable_const (f 0)),
      integral_const, probReal_univ, one_smul]
    field_simp
    ring
  have hftc : ∀ y : ℝ, f y - f 0 = ∫ t in (0 : ℝ)..y, deriv f t := by
    intro y
    have hlipOn : LipschitzOnWith 1 f (Set.uIcc 0 y) := hf.lipschitzOnWith
    exact (hlipOn.absolutelyContinuousOnInterval.integral_deriv_eq_sub).symm
  rw [hshift]
  simp_rw [hftc]
  have hderiv_le : ∀ t : ℝ, |deriv f t| ≤ 1 := by
    intro t
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := t) hf
  rw [kr_integral_identity hn x (measurable_deriv f) hderiv_le]
  unfold W1emp
  calc |∫ t : ℝ, deriv f t * (gaussCDF t - empCDF x t)|
      ≤ ∫ t : ℝ, |deriv f t * (gaussCDF t - empCDF x t)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : ℝ => deriv f t * (gaussCDF t - empCDF x t))
    _ ≤ ∫ t : ℝ, |empCDF x t - gaussCDF t| := by
        refine integral_mono ?_ (integrable_empCDF_sub_gaussCDF hn x) (fun t => ?_)
        · refine (integrable_empCDF_sub_gaussCDF hn x).mono'
            ((measurable_deriv f).mul (measurable_gaussCDF.sub (measurable_empCDF x))).abs.aestronglyMeasurable ?_
          filter_upwards with t
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_sub_comm]
          exact mul_le_of_le_one_left (abs_nonneg _) (hderiv_le t)
        · rw [abs_mul, abs_sub_comm]
          exact mul_le_of_le_one_left (abs_nonneg _) (hderiv_le t)

private lemma kr_attainment {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧
      (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1 = W1emp x := by
  let s : ℝ → ℝ := fun t => if empCDF x t ≤ gaussCDF t then (1 : ℝ) else (-1 : ℝ)
  have hs_meas : Measurable s :=
    measurable_const.ite (measurableSet_le (measurable_empCDF x) measurable_gaussCDF) measurable_const
  have hs_le : ∀ t : ℝ, |s t| ≤ 1 := by
    intro t; dsimp only [s]; split_ifs <;> norm_num
  have hs_int : ∀ a b : ℝ, IntervalIntegrable s volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      hs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    exact hs_le t
  let f : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, s t
  have hflip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
    have hsub : (∫ t in (0 : ℝ)..y, s t) - (∫ t in (0 : ℝ)..z, s t) = ∫ t in z..y, s t := by
      have := intervalIntegral.integral_add_adjacent_intervals (hs_int 0 z) (hs_int z y)
      linarith
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := y) (C := 1)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hs_le t)
    simpa [Real.norm_eq_abs, one_mul, abs_sub_comm] using hbd
  refine ⟨f, hflip, ?_⟩
  dsimp only [f]
  rw [kr_integral_identity hn x hs_meas hs_le]
  unfold W1emp
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [s]
  split_ifs with h
  · rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · push Not at h
    rw [neg_one_mul, neg_sub, abs_of_nonneg (sub_nonneg.mpr (le_of_lt h))]

/-! ### Section 3: Moments of the Empirical CDF and Tonelli Swap -/

private lemma abs_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (h1 : Integrable (fun ω => |Z ω|) μ) (h2 : Integrable (fun ω => (Z ω) ^ 2) μ) :
    (∫ ω, |Z ω| ∂μ) ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂μ := by
  set c := ∫ ω, |Z ω| ∂μ
  have h0 : 0 ≤ ∫ ω, (|Z ω| - c) ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hexp : ∀ ω, (|Z ω| - c) ^ 2 = (Z ω) ^ 2 - 2 * c * |Z ω| + c ^ 2 := by
    intro ω
    have hsq : |Z ω| ^ 2 = (Z ω) ^ 2 := sq_abs (Z ω)
    nlinarith
  simp_rw [hexp] at h0
  have hsub : Integrable (fun ω => (Z ω) ^ 2 - 2 * c * |Z ω|) μ :=
    h2.sub (h1.const_mul (2 * c))
  have hadd := integral_add hsub (integrable_const (c ^ 2))
  have hsub_eq := integral_sub h2 (h1.const_mul (2 * c))
  have hmul_eq : ∫ ω, 2 * c * |Z ω| ∂μ = 2 * c * c := integral_const_mul (2 * c) (fun ω => |Z ω|)
  have hconst_eq : ∫ _ : Ω, c ^ 2 ∂μ = c ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  linarith

private lemma single_bern_integral (t : ℝ) :
    ∫ y, ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ∂gaussianReal 0 1 = 0 := by
  have hind : (fun y : ℝ => if y ≤ t then (1 : ℝ) else 0) =
      (Set.Iic t).indicator (fun _ => (1 : ℝ)) := by
    ext y; simp [Set.indicator]
  have hint : Integrable (fun y : ℝ => if y ≤ t then (1 : ℝ) else 0) (gaussianReal 0 1) := by
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [integral_sub hint (integrable_const _), hind, integral_indicator measurableSet_Iic,
    setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, probReal_univ,
    one_mul, Measure.real_def]
  unfold gaussCDF
  ring

private lemma single_bern_sq_integral (t : ℝ) :
    ∫ y, ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 2 ∂gaussianReal 0 1 =
      gaussCDF t * (1 - gaussCDF t) := by
  set p := gaussCDF t
  have hpt : ∀ y : ℝ,
      ((if y ≤ t then (1 : ℝ) else 0) - p) ^ 2 =
        (1 - 2 * p) * (if y ≤ t then (1 : ℝ) else 0) + p ^ 2 := by
    intro y; split_ifs <;> ring
  simp_rw [hpt]
  have hind : (fun y : ℝ => if y ≤ t then (1 : ℝ) else 0) =
      (Set.Iic t).indicator (fun _ => (1 : ℝ)) := by
    ext y; simp [Set.indicator]
  have hint : Integrable (fun y : ℝ => if y ≤ t then (1 : ℝ) else 0) (gaussianReal 0 1) := by
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    hind, integral_indicator measurableSet_Iic, setIntegral_const, integral_const,
    smul_eq_mul, smul_eq_mul, mul_one, probReal_univ, one_mul, Measure.real_def]
  change (1 - 2 * p) * p + p ^ 2 = p * (1 - p)
  ring

private lemma single_bern_pow_four_le (t : ℝ) :
    ∫ y, ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 4 ∂gaussianReal 0 1 ≤
      gaussCDF t * (1 - gaussCDF t) := by
  rw [← single_bern_sq_integral t]
  have hm : Measurable (fun y : ℝ => (if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) :=
    (measurable_const.ite measurableSet_Iic measurable_const).sub measurable_const
  have hbd : ∀ y : ℝ, |(if y ≤ t then (1 : ℝ) else 0) - gaussCDF t| ≤ 1 := by
    intro y
    have h0 := gaussCDF_nonneg t
    have h1 := gaussCDF_le_one t
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hint4 : Integrable (fun y : ℝ => ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 4)
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (hm.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd y)
  have hint2 : Integrable (fun y : ℝ => ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 2)
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd y)
  refine integral_mono hint4 hint2 (fun y => ?_)
  have hsq : ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 2 ≤ 1 := by
    have := hbd y
    rw [abs_le] at this
    nlinarith
  nlinarith [sq_nonneg ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t)]

private lemma bern_coord_iIndep (n : ℕ) (t : ℝ) :
    iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) =>
      (if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) (gaussPi n) := by
  have hm : Measurable (fun y : ℝ => (if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) :=
    (measurable_const.ite measurableSet_Iic measurable_const).sub measurable_const
  exact iIndepFun_pi (fun _ => hm.aemeasurable)

private lemma bern_coord_integral_pow (n : ℕ) (t : ℝ) (i : Fin n) (k : ℕ) :
    ∫ x, ((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ k ∂gaussPi n =
      ∫ y, ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ k ∂gaussianReal 0 1 := by
  have hm : Measurable (fun y : ℝ => ((if y ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ k) :=
    ((measurable_const.ite measurableSet_Iic measurable_const).sub measurable_const).pow_const k
  unfold gaussPi
  have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have heq := integral_map (μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at heq
  exact heq.symm

private lemma integrable_bern_prod {n : ℕ} (t : ℝ) (s : Finset (Fin n)) (e : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ =>
      ∏ i ∈ s, ((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ e i) (gaussPi n) := by
  have hm : Measurable (fun x : Fin n → ℝ =>
      ∏ i ∈ s, ((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ e i) := by
    refine Finset.measurable_prod s fun i _ => ?_
    exact (((measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).sub
      measurable_const).pow_const (e i)).comp (measurable_pi_apply i)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  have hbd : |(if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t| ≤ 1 := by
    have h0 := gaussCDF_nonneg t
    have h1 := gaussCDF_le_one t
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact pow_le_one₀ (abs_nonneg _) hbd

private lemma empCDF_second_moment {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∫ x, (empCDF x t - gaussCDF t) ^ 2 ∂gaussPi n =
      gaussCDF t * (1 - gaussCDF t) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i x => (if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t
  have hrewrite : ∀ x : Fin n → ℝ,
      (empCDF x t - gaussCDF t) ^ 2 =
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, Y i x * Y j x := by
    intro x
    have h1 : empCDF x t - gaussCDF t = (1 / (n : ℝ)) * ∑ i : Fin n, Y i x := by
      unfold empCDF
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [h1, mul_pow, one_div_pow, sq (∑ i : Fin n, Y i x), Finset.sum_mul_sum]
  simp_rw [hrewrite]
  rw [integral_const_mul]
  have hint_ij : ∀ i j : Fin n, Integrable (fun x => Y i x * Y j x) (gaussPi n) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      convert integrable_bern_prod t {i} (fun _ => 2) using 1
      ext x; simp [Y, sq]
    · convert integrable_bern_prod t {i, j} (fun _ => 1) using 1
      ext x; simp [Y, Finset.prod_pair hij]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
  have hterm : ∀ i : Fin n,
      (∫ x, ∑ j : Fin n, Y i x * Y j x ∂gaussPi n) = gaussCDF t * (1 - gaussCDF t) := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ => hint_ij i j)]
    rw [Finset.sum_eq_single i]
    · have hsq : (fun x => Y i x * Y i x) = fun x => (Y i x) ^ 2 := by ext x; ring
      rw [hsq, bern_coord_integral_pow n t i 2, single_bern_sq_integral t]
    · intro j _ hji
      have hind := (bern_coord_iIndep n t).indepFun hji.symm
      have hmi : AEStronglyMeasurable (Y i) (gaussPi n) :=
        (((measurable_const.ite measurableSet_Iic measurable_const).sub
          measurable_const).comp (measurable_pi_apply i)).aestronglyMeasurable
      have hmj : AEStronglyMeasurable (Y j) (gaussPi n) :=
        (((measurable_const.ite measurableSet_Iic measurable_const).sub
          measurable_const).comp (measurable_pi_apply j)).aestronglyMeasurable
      rw [hind.integral_fun_mul_eq_mul_integral hmi hmj]
      have hzi : ∫ x, Y i x ∂gaussPi n = 0 := by
        have h1 := bern_coord_integral_pow n t i 1
        simp only [pow_one] at h1
        exact h1.trans (single_bern_integral t)
      rw [hzi, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma empCDF_first_moment_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n ≤
      Real.sqrt (gaussCDF t * (1 - gaussCDF t)) / Real.sqrt (n : ℝ) := by
  have hm : Measurable (fun x : Fin n → ℝ => empCDF x t - gaussCDF t) := by
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)).sub
      measurable_const
    exact (measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).comp
      (measurable_pi_apply i)
  have hbd : ∀ x : Fin n → ℝ, |empCDF x t - gaussCDF t| ≤ 1 := by
    intro x
    rw [abs_le]
    constructor <;> linarith [empCDF_nonneg x t, empCDF_le_one hn x t,
      gaussCDF_nonneg t, gaussCDF_le_one t]
  have h1 : Integrable (fun x => |empCDF x t - gaussCDF t|) (gaussPi n) :=
    (integrable_const (1 : ℝ)).mono' hm.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbd x)
  have h2 : Integrable (fun x => (empCDF x t - gaussCDF t) ^ 2) (gaussPi n) :=
    (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hbd x))
  have hcs := abs_integral_sq_le h1 h2
  rw [empCDF_second_moment hn t] at hcs
  have hnn : 0 ≤ ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n :=
    integral_nonneg (fun _ => abs_nonneg _)
  calc ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n
      = Real.sqrt ((∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (gaussCDF t * (1 - gaussCDF t) / (n : ℝ)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (gaussCDF t * (1 - gaussCDF t)) / Real.sqrt (n : ℝ) :=
        Real.sqrt_div (mul_nonneg (gaussCDF_nonneg t) (by linarith [gaussCDF_le_one t])) _

private lemma W1emp_integrable_and_swap {n : ℕ} (hn : 1 ≤ n) :
    Integrable W1emp (gaussPi n) ∧
    (∫ x, W1emp x ∂gaussPi n) = ∫ t : ℝ, ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n := by
  let F : (Fin n → ℝ) × ℝ → ℝ := fun p => |empCDF p.1 p.2 - gaussCDF p.2|
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => empCDF p.1 p.2) := by
      unfold empCDF
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
      have hset : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 i ≤ p.2} :=
        (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_snd).measurableSet
      exact measurable_const.ite hset measurable_const
    exact (h1.sub (measurable_gaussCDF.comp measurable_snd)).abs
  have hF_int : Integrable F ((gaussPi n).prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun t => ?_
      refine (integrable_const (1 : ℝ)).mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      constructor <;> linarith [empCDF_nonneg x t, empCDF_le_one hn x t,
        gaussCDF_nonneg t, gaussCDF_le_one t]
    · refine (integrable_sqrt_gaussCDF.div_const (Real.sqrt (n : ℝ))).mono'
        (hF_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
      filter_upwards with t
      have hnorm : (fun x => ‖F (x, t)‖) = fun x => |empCDF x t - gaussCDF t| := by
        ext x; exact Real.norm_of_nonneg (abs_nonneg _)
      rw [hnorm, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact empCDF_first_moment_le hn t
  exact ⟨hF_int.integral_prod_left, integral_integral_swap hF_int⟩

private lemma bobkov_ledoux_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, W1emp x ∂gaussPi n ≤
      (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) / Real.sqrt (n : ℝ) := by
  rw [(W1emp_integrable_and_swap hn).2, ← integral_div]
  have hF_meas : Measurable (fun p : (Fin n → ℝ) × ℝ => |empCDF p.1 p.2 - gaussCDF p.2|) := by
    have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => empCDF p.1 p.2) := by
      unfold empCDF
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
      exact measurable_const.ite
        (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_snd).measurableSet
        measurable_const
    exact (h1.sub (measurable_gaussCDF.comp measurable_snd)).abs
  have hint_lhs : Integrable (fun t : ℝ => ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n) volume := by
    refine (integrable_sqrt_gaussCDF.div_const (Real.sqrt (n : ℝ))).mono'
      (hF_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact empCDF_first_moment_le hn t
  exact integral_mono hint_lhs (integrable_sqrt_gaussCDF.div_const _)
    (fun t => empCDF_first_moment_le hn t)

/-! ### Section 4: Part 3 — Matching Sharp `Ω(1 / √n)` Lower Bound -/

private lemma fourth_moment_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (h1 : Integrable (fun ω => |Z ω|) μ)
    (h2 : Integrable (fun ω => (Z ω) ^ 2) μ)
    (h4 : Integrable (fun ω => (Z ω) ^ 4) μ)
    (h2_pos : 0 < ∫ ω, (Z ω) ^ 2 ∂μ)
    (h4_pos : 0 < ∫ ω, (Z ω) ^ 4 ∂μ) :
    (∫ ω, (Z ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Z ω) ^ 2 ∂μ) / Real.sqrt (∫ ω, (Z ω) ^ 4 ∂μ) ≤
      ∫ ω, |Z ω| ∂μ := by
  set I1 := ∫ ω, |Z ω| ∂μ
  set I2 := ∫ ω, (Z ω) ^ 2 ∂μ
  set I4 := ∫ ω, (Z ω) ^ 4 ∂μ
  set a := Real.sqrt (I4 / I2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos h4_pos h2_pos)
  have ha_sq : a ^ 2 = I4 / I2 := Real.sq_sqrt (le_of_lt (div_pos h4_pos h2_pos))
  have hpt : ∀ ω, 3 * a ^ 2 * (Z ω) ^ 2 ≤ 2 * a ^ 3 * |Z ω| + (Z ω) ^ 4 := by
    intro ω
    have hnn : 0 ≤ |Z ω| * (|Z ω| - a) ^ 2 * (|Z ω| + 2 * a) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by linarith [abs_nonneg (Z ω)])
    have h4eq : |Z ω| ^ 4 = (Z ω) ^ 4 := by
      have : |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    have h2eq : |Z ω| ^ 2 = (Z ω) ^ 2 := sq_abs (Z ω)
    nlinarith
  have hint := integral_mono (h2.const_mul (3 * a ^ 2)) ((h1.const_mul (2 * a ^ 3)).add h4) hpt
  have hlhs_eq : ∫ ω, 3 * a ^ 2 * (Z ω) ^ 2 ∂μ = 3 * a ^ 2 * I2 :=
    integral_const_mul (3 * a ^ 2) (fun ω => (Z ω) ^ 2)
  have hrhs_eq : ∫ ω, (2 * a ^ 3 * |Z ω| + (Z ω) ^ 4) ∂μ = 2 * a ^ 3 * I1 + I4 := by
    have hadd := integral_add (h1.const_mul (2 * a ^ 3)) h4
    rw [hadd, integral_const_mul]
  have hint' : 3 * a ^ 2 * I2 ≤ 2 * a ^ 3 * I1 + I4 := by
    dsimp only [Pi.add_apply] at hint
    linarith
  have h3 : 3 * a ^ 2 * I2 = 3 * I4 := by
    calc 3 * a ^ 2 * I2 = 3 * (a ^ 2 * I2) := by ring
      _ = 3 * (I4 / I2 * I2) := by rw [ha_sq]
      _ = 3 * I4 := by rw [div_mul_cancel₀ I4 (ne_of_gt h2_pos)]
  have ha3 : a ^ 3 = (I4 / I2) * a := by rw [pow_succ, ha_sq]
  have hstep : I4 ≤ (I4 / I2) * a * I1 := by
    rw [h3, ha3] at hint'
    linarith
  have hstep2 : I2 ≤ a * I1 := by
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (div_pos h2_pos h4_pos))
    have hlhs : (I2 / I4) * I4 = I2 := div_mul_cancel₀ I2 (ne_of_gt h4_pos)
    have hrhs : (I2 / I4) * ((I4 / I2) * a * I1) = a * I1 := by
      field_simp
    linarith
  have ha_eq : a = Real.sqrt I4 / Real.sqrt I2 := Real.sqrt_div (le_of_lt h4_pos) I2
  rw [ha_eq] at hstep2
  have hs2 : 0 < Real.sqrt I2 := Real.sqrt_pos.mpr h2_pos
  have hs4 : 0 < Real.sqrt I4 := Real.sqrt_pos.mpr h4_pos
  rw [div_le_iff₀ hs4]
  have hmul2 := mul_le_mul_of_nonneg_right hstep2 (le_of_lt hs2)
  have hrhs2 : Real.sqrt I4 / Real.sqrt I2 * I1 * Real.sqrt I2 = I1 * Real.sqrt I4 := by
    field_simp
  linarith

private lemma fourth_moment_quad_zero {n : ℕ} (t : ℝ) {i j k l : Fin n}
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) :
    ∫ x, (((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
          ((if x j ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
          ((if x k ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
          ((if x l ≤ t then (1 : ℝ) else 0) - gaussCDF t)) ∂gaussPi n = 0 := by
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun m x => (if x m ≤ t then (1 : ℝ) else 0) - gaussCDF t
  let g : (Fin n → ℝ) → ℝ := fun x => Y j x * Y k x * Y l x
  have hmeas_Y : ∀ m : Fin n, Measurable (Y m) := fun m =>
    ((measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).sub
      measurable_const).comp (measurable_pi_apply m)
  have hS : Disjoint ({i} : Finset (Fin n)) ({j, k, l} : Finset (Fin n)) := by
    simp [h1, h2, h3]
  have hind_set := (bern_coord_iIndep n t).indepFun_finset ({i} : Finset (Fin n))
    ({j, k, l} : Finset (Fin n)) hS (fun m => hmeas_Y m)
  let φ : (({i} : Finset (Fin n)) → ℝ) → ℝ := fun f => f ⟨i, Finset.mem_singleton_self i⟩
  let ψ : (({j, k, l} : Finset (Fin n)) → ℝ) → ℝ := fun f =>
    f ⟨j, by simp⟩ * f ⟨k, by simp⟩ * f ⟨l, by simp⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := by
    change Measurable (fun f : (({j, k, l} : Finset (Fin n)) → ℝ) =>
      f ⟨j, by simp⟩ * f ⟨k, by simp⟩ * f ⟨l, by simp⟩)
    exact ((measurable_pi_apply (⟨j, by simp⟩ : ({j, k, l} : Finset (Fin n)))).mul
      (measurable_pi_apply (⟨k, by simp⟩ : ({j, k, l} : Finset (Fin n))))).mul
      (measurable_pi_apply (⟨l, by simp⟩ : ({j, k, l} : Finset (Fin n))))
  have hind : IndepFun (Y i) g (gaussPi n) := hind_set.comp hφ hψ
  have hg_meas : AEStronglyMeasurable g (gaussPi n) :=
    (((hmeas_Y j).mul (hmeas_Y k)).mul (hmeas_Y l)).aestronglyMeasurable
  have heq : (fun x => Y i x * Y j x * Y k x * Y l x) = fun x => Y i x * g x := by
    ext x; dsimp only [g]; ring
  rw [show (fun x => (((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
        ((if x j ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
        ((if x k ≤ t then (1 : ℝ) else 0) - gaussCDF t) *
        ((if x l ≤ t then (1 : ℝ) else 0) - gaussCDF t))) = fun x => Y i x * g x from heq]
  rw [hind.integral_fun_mul_eq_mul_integral (hmeas_Y i).aestronglyMeasurable hg_meas]
  have hzi : ∫ x, Y i x ∂gaussPi n = 0 := by
    have h1 := bern_coord_integral_pow n t i 1
    simp only [pow_one] at h1
    exact h1.trans (single_bern_integral t)
  rw [hzi, zero_mul]

private lemma fourth_moment_pair_val {n : ℕ} (t : ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, (((if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 2 *
          ((if x j ≤ t then (1 : ℝ) else 0) - gaussCDF t) ^ 2) ∂gaussPi n =
      (gaussCDF t * (1 - gaussCDF t)) ^ 2 := by
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun m x => (if x m ≤ t then (1 : ℝ) else 0) - gaussCDF t
  have hmeas_Y : ∀ m : Fin n, Measurable (Y m) := fun m =>
    ((measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).sub
      measurable_const).comp (measurable_pi_apply m)
  have hind : IndepFun (fun x => (Y i x) ^ 2) (fun x => (Y j x) ^ 2) (gaussPi n) :=
    ((bern_coord_iIndep n t).indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [hind.integral_fun_mul_eq_mul_integral
    ((hmeas_Y i).pow_const 2).aestronglyMeasurable ((hmeas_Y j).pow_const 2).aestronglyMeasurable]
  rw [bern_coord_integral_pow n t i 2, bern_coord_integral_pow n t j 2,
    single_bern_sq_integral t, sq]

private lemma empCDF_fourth_moment_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n ≤
      (gaussCDF t * (1 - gaussCDF t) +
        3 * (n : ℝ) * (gaussCDF t * (1 - gaussCDF t)) ^ 2) / (n : ℝ) ^ 3 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i x => (if x i ≤ t then (1 : ℝ) else 0) - gaussCDF t
  set v := gaussCDF t * (1 - gaussCDF t)
  have hrewrite : ∀ x : Fin n → ℝ,
      (empCDF x t - gaussCDF t) ^ 4 =
        (1 / (n : ℝ) ^ 4) *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            Y i x * Y j x * Y k x * Y l x := by
    intro x
    have h1 : empCDF x t - gaussCDF t = (1 / (n : ℝ)) * ∑ i : Fin n, Y i x := by
      unfold empCDF
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [h1, mul_pow, one_div_pow]
    congr 1
    have hpow4 : (∑ i : Fin n, Y i x) ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y i x * Y j x * Y k x * Y l x := by
      calc (∑ i : Fin n, Y i x) ^ 4
          = ((∑ i : Fin n, Y i x) * (∑ j : Fin n, Y j x)) *
              (∑ k : Fin n, Y k x) * (∑ l : Fin n, Y l x) := by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, Y i x * Y j x) *
              (∑ k : Fin n, Y k x) * (∑ l : Fin n, Y l x) := by
            rw [Finset.sum_mul_sum]
        _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Y i x * Y j x * Y k x) *
              (∑ l : Fin n, Y l x) := by
            congr 1
            simp_rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              Y i x * Y j x * Y k x * Y l x := by
            simp_rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
    exact hpow4
  have hint_quad : ∀ i j k l : Fin n,
      Integrable (fun x => Y i x * Y j x * Y k x * Y l x) (gaussPi n) := by
    intro i j k l
    have hmeas_Y : ∀ m : Fin n, Measurable (Y m) := fun m =>
      ((measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).sub
        measurable_const).comp (measurable_pi_apply m)
    refine (integrable_const (1 : ℝ)).mono'
      ((((hmeas_Y i).mul (hmeas_Y j)).mul (hmeas_Y k)).mul (hmeas_Y l)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hbd : ∀ m : Fin n, |Y m x| ≤ 1 := by
      intro m; dsimp only [Y]; split_ifs <;> rw [abs_le] <;>
        constructor <;> linarith [gaussCDF_nonneg t, gaussCDF_le_one t]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h12 : |Y i x| * |Y j x| ≤ 1 := mul_le_one₀ (hbd i) (abs_nonneg _) (hbd j)
    have h123 : |Y i x| * |Y j x| * |Y k x| ≤ 1 := mul_le_one₀ h12 (abs_nonneg _) (hbd k)
    exact mul_le_one₀ h123 (abs_nonneg _) (hbd l)
  simp_rw [hrewrite]
  rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun k _ =>
        integrable_finsetSum Finset.univ (fun l _ => hint_quad i j k l))))]
  have hterm_le : ∀ i j k l : Fin n,
      (∫ x, Y i x * Y j x * Y k x * Y l x ∂gaussPi n) ≤
        (if i = j ∧ j = k ∧ k = l then v else 0) +
        (if i = j ∧ k = l ∧ i ≠ k then v ^ 2 else 0) +
        (if i = k ∧ j = l ∧ i ≠ j then v ^ 2 else 0) +
        (if i = l ∧ j = k ∧ i ≠ j then v ^ 2 else 0) := by
    intro i j k l
    by_cases hi : i ≠ j ∧ i ≠ k ∧ i ≠ l
    · rw [fourth_moment_quad_zero t hi.1 hi.2.1 hi.2.2]
      have h1 : ¬ (i = j ∧ j = k ∧ k = l) := fun h => hi.1 h.1
      have h2 : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun h => hi.1 h.1
      have h3 : ¬ (i = k ∧ j = l ∧ i ≠ j) := fun h => hi.2.1 h.1
      have h4 : ¬ (i = l ∧ j = k ∧ i ≠ j) := fun h => hi.2.2 h.1
      simp [h1, h2, h3, h4]
    by_cases hj : j ≠ i ∧ j ≠ k ∧ j ≠ l
    · have hcomm : (fun x => Y i x * Y j x * Y k x * Y l x) =
          fun x => Y j x * Y i x * Y k x * Y l x := by ext x; ring
      rw [hcomm, fourth_moment_quad_zero t hj.1 hj.2.1 hj.2.2]
      have h1 : ¬ (i = j ∧ j = k ∧ k = l) := fun h => hj.1 h.1.symm
      have h2 : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun h => hj.1 h.1.symm
      have h3 : ¬ (i = k ∧ j = l ∧ i ≠ j) := fun h => hj.2.2 h.2.1
      have h4 : ¬ (i = l ∧ j = k ∧ i ≠ j) := fun h => hj.2.1 h.2.1
      simp [h1, h2, h3, h4]
    by_cases hk : k ≠ i ∧ k ≠ j ∧ k ≠ l
    · have hcomm : (fun x => Y i x * Y j x * Y k x * Y l x) =
          fun x => Y k x * Y i x * Y j x * Y l x := by ext x; ring
      rw [hcomm, fourth_moment_quad_zero t hk.1 hk.2.1 hk.2.2]
      have h1 : ¬ (i = j ∧ j = k ∧ k = l) := fun h => hk.2.1 h.2.1.symm
      have h2 : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun h => hk.2.2 h.2.1
      have h3 : ¬ (i = k ∧ j = l ∧ i ≠ j) := fun h => hk.1 h.1.symm
      have h4 : ¬ (i = l ∧ j = k ∧ i ≠ j) := fun h => hk.2.1 h.2.1.symm
      simp [h1, h2, h3, h4]
    by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
    · have hcomm : (fun x => Y i x * Y j x * Y k x * Y l x) =
          fun x => Y l x * Y i x * Y j x * Y k x := by ext x; ring
      rw [hcomm, fourth_moment_quad_zero t hl.1 hl.2.1 hl.2.2]
      have h1 : ¬ (i = j ∧ j = k ∧ k = l) := fun h => hl.2.2 h.2.2.symm
      have h2 : ¬ (i = j ∧ k = l ∧ i ≠ k) := fun h => hl.2.2 h.2.1.symm
      have h3 : ¬ (i = k ∧ j = l ∧ i ≠ j) := fun h => hl.2.1 h.2.1.symm
      have h4 : ¬ (i = l ∧ j = k ∧ i ≠ j) := fun h => hl.1 h.1.symm
      simp [h1, h2, h3, h4]
    push Not at hi hj hk hl
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        have hil : i = l := by
          by_contra hne
          exact hne (hl (Ne.symm hne) (Ne.symm hne)).symm
        subst hil
        have hpow : (fun x => Y i x * Y i x * Y i x * Y i x) = fun x => (Y i x) ^ 4 := by
          ext x; ring
        rw [hpow, bern_coord_integral_pow n t i 4]
        simp only [true_and, ne_eq, not_true_eq_false, and_false, ite_true, ite_false, add_zero]
        exact single_bern_pow_four_le t
      · have hkl : k = l := hk (Ne.symm hik) (Ne.symm hik)
        subst hkl
        have hpow : (fun x => Y i x * Y i x * Y k x * Y k x) =
            fun x => (Y i x) ^ 2 * (Y k x) ^ 2 := by ext x; ring
        rw [hpow, fourth_moment_pair_val t hik]
        simp only [hik, true_and, ne_eq, not_false_eq_true, and_true, false_and, ite_true,
          ite_false, zero_add, add_zero]
        exact le_rfl
    · by_cases hik : i = k
      · subst hik
        have hjl : j = l := hj (Ne.symm hij) (Ne.symm hij)
        subst hjl
        have hpow : (fun x => Y i x * Y j x * Y i x * Y j x) =
            fun x => (Y i x) ^ 2 * (Y j x) ^ 2 := by ext x; ring
        rw [hpow, fourth_moment_pair_val t hij]
        simp only [hij, ne_eq, not_false_eq_true, and_true, false_and, ite_true,
          ite_false, zero_add, add_zero]
        exact le_rfl
      · have hil : i = l := hi hij hik
        subst hil
        have hjk : j = k := by
          by_contra hne
          exact hij (hj (Ne.symm hij) hne).symm
        subst hjk
        have hpow : (fun x => Y i x * Y j x * Y j x * Y i x) =
            fun x => (Y i x) ^ 2 * (Y j x) ^ 2 := by ext x; ring
        rw [hpow, fourth_moment_pair_val t hij]
        simp only [hij, ne_eq, not_false_eq_true, and_true, false_and, ite_true,
          ite_false, zero_add, add_zero]
        exact le_rfl
  have hsum_le :
      (∑ i : Fin n, ∫ x, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y i x * Y j x * Y k x * Y l x ∂gaussPi n) ≤
        (n : ℝ) * v + 3 * (n : ℝ) * (n : ℝ) * v ^ 2 := by
    have hsplit : ∀ i : Fin n,
        (∫ x, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            Y i x * Y j x * Y k x * Y l x ∂gaussPi n) =
          ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ∫ x, Y i x * Y j x * Y k x * Y l x ∂gaussPi n := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ =>
        integrable_finsetSum Finset.univ (fun k _ =>
          integrable_finsetSum Finset.univ (fun l _ => hint_quad i j k l)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum Finset.univ (fun k _ =>
        integrable_finsetSum Finset.univ (fun l _ => hint_quad i j k l))]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact integral_finsetSum Finset.univ (fun l _ => hint_quad i j k l)
    simp_rw [hsplit]
    have hstep1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ∫ x, Y i x * Y j x * Y k x * Y l x ∂gaussPi n) ≤
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((if i = j ∧ j = k ∧ k = l then v else 0) +
             (if i = j ∧ k = l ∧ i ≠ k then v ^ 2 else 0) +
             (if i = k ∧ j = l ∧ i ≠ j then v ^ 2 else 0) +
             (if i = l ∧ j = k ∧ i ≠ j then v ^ 2 else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm_le i j k l
    refine le_trans hstep1 ?_
    simp_rw [Finset.sum_add_distrib]
    have hs0 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = j ∧ j = k ∧ k = l then v else 0) = (n : ℝ) * v := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = j ∧ j = k ∧ k = l then v else 0) = v := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Ne.symm hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hki
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hji
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp [hinner]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = j ∧ k = l ∧ i ≠ k then v ^ 2 else 0) ≤ (n : ℝ) * (n : ℝ) * v ^ 2 := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = j ∧ k = l ∧ i ≠ k then v ^ 2 else 0) ≤ (n : ℝ) * v ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · calc (∑ k : Fin n, ∑ l : Fin n, if i = i ∧ k = l ∧ i ≠ k then v ^ 2 else 0)
              ≤ ∑ k : Fin n, v ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [Finset.sum_eq_single k]
                · split_ifs
                  · exact le_rfl
                  · exact sq_nonneg v
                · intro l _ hlk; simp [Ne.symm hlk]
                · intro hk; exact absurd (Finset.mem_univ k) hk
            _ = (n : ℝ) * v ^ 2 := by simp
        · intro j _ hji
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc _ ≤ ∑ _i : Fin n, (n : ℝ) * v ^ 2 := Finset.sum_le_sum fun i _ => hinner i
        _ = (n : ℝ) * (n : ℝ) * v ^ 2 := by simp [mul_assoc]
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = k ∧ j = l ∧ i ≠ j then v ^ 2 else 0) ≤ (n : ℝ) * (n : ℝ) * v ^ 2 := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = k ∧ j = l ∧ i ≠ j then v ^ 2 else 0) ≤ (n : ℝ) * v ^ 2 := by
        intro i
        calc (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              if i = k ∧ j = l ∧ i ≠ j then v ^ 2 else 0)
            ≤ ∑ j : Fin n, v ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · split_ifs
                  · exact le_rfl
                  · exact sq_nonneg v
                · intro l _ hlj; simp [Ne.symm hlj]
                · intro hj; exact absurd (Finset.mem_univ j) hj
              · intro k _ hki
                refine Finset.sum_eq_zero fun l _ => ?_
                simp [Ne.symm hki]
              · intro hi; exact absurd (Finset.mem_univ i) hi
          _ = (n : ℝ) * v ^ 2 := by simp
      calc _ ≤ ∑ _i : Fin n, (n : ℝ) * v ^ 2 := Finset.sum_le_sum fun i _ => hinner i
        _ = (n : ℝ) * (n : ℝ) * v ^ 2 := by simp [mul_assoc]
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = l ∧ j = k ∧ i ≠ j then v ^ 2 else 0) ≤ (n : ℝ) * (n : ℝ) * v ^ 2 := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if i = l ∧ j = k ∧ i ≠ j then v ^ 2 else 0) ≤ (n : ℝ) * v ^ 2 := by
        intro i
        calc (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              if i = l ∧ j = k ∧ i ≠ j then v ^ 2 else 0)
            ≤ ∑ j : Fin n, v ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single i]
                · split_ifs
                  · exact le_rfl
                  · exact sq_nonneg v
                · intro l _ hli; simp [Ne.symm hli]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · intro k _ hkj
                refine Finset.sum_eq_zero fun l _ => ?_
                simp [Ne.symm hkj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
          _ = (n : ℝ) * v ^ 2 := by simp
      calc _ ≤ ∑ _i : Fin n, (n : ℝ) * v ^ 2 := Finset.sum_le_sum fun i _ => hinner i
        _ = (n : ℝ) * (n : ℝ) * v ^ 2 := by simp [mul_assoc]
    linarith
  calc (1 / (n : ℝ) ^ 4) *
        (∑ i : Fin n, ∫ x, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y i x * Y j x * Y k x * Y l x ∂gaussPi n)
      ≤ (1 / (n : ℝ) ^ 4) * ((n : ℝ) * v + 3 * (n : ℝ) * (n : ℝ) * v ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (v + 3 * (n : ℝ) * v ^ 2) / (n : ℝ) ^ 3 := by field_simp

private lemma empCDF_first_moment_ge_mid {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set v := gaussCDF t * (1 - gaussCDF t)
  obtain ⟨ht1, ht2⟩ := gaussCDF_mid_bounds ht
  have hv_ge : (3 / 16 : ℝ) ≤ v := by nlinarith
  have hv_pos : 0 < v := by linarith
  have hm : Measurable (fun x : Fin n → ℝ => empCDF x t - gaussCDF t) := by
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)).sub
      measurable_const
    exact (measurable_const.ite (measurableSet_Iic (a := t)) measurable_const).comp
      (measurable_pi_apply i)
  have hbd : ∀ x : Fin n → ℝ, |empCDF x t - gaussCDF t| ≤ 1 := by
    intro x; rw [abs_le]
    constructor <;> linarith [empCDF_nonneg x t, empCDF_le_one hn x t,
      gaussCDF_nonneg t, gaussCDF_le_one t]
  have h1 : Integrable (fun x => |empCDF x t - gaussCDF t|) (gaussPi n) :=
    (integrable_const (1 : ℝ)).mono' hm.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbd x)
  have h2 : Integrable (fun x => (empCDF x t - gaussCDF t) ^ 2) (gaussPi n) :=
    (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hbd x))
  have h4 : Integrable (fun x => (empCDF x t - gaussCDF t) ^ 4) (gaussPi n) :=
    (integrable_const (1 : ℝ)).mono' (hm.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hbd x))
  have hI2 : ∫ x, (empCDF x t - gaussCDF t) ^ 2 ∂gaussPi n = v / (n : ℝ) :=
    empCDF_second_moment hn t
  have hI2_pos : 0 < ∫ x, (empCDF x t - gaussCDF t) ^ 2 ∂gaussPi n := by
    rw [hI2]; exact div_pos hv_pos hn_pos
  have hI4_pos : 0 < ∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n := by
    have habs : (fun x : Fin n → ℝ => |(empCDF x t - gaussCDF t) ^ 2|) =
        fun x => (empCDF x t - gaussCDF t) ^ 2 := by
      ext x; exact abs_of_nonneg (sq_nonneg _)
    have hpow : (fun x : Fin n → ℝ => ((empCDF x t - gaussCDF t) ^ 2) ^ 2) =
        fun x => (empCDF x t - gaussCDF t) ^ 4 := by
      ext x; ring
    have h2abs : Integrable (fun x => |(empCDF x t - gaussCDF t) ^ 2|) (gaussPi n) := by
      rw [habs]; exact h2
    have h4sq : Integrable (fun x => ((empCDF x t - gaussCDF t) ^ 2) ^ 2) (gaussPi n) := by
      rw [hpow]; exact h4
    have hcs := abs_integral_sq_le (Z := fun x => (empCDF x t - gaussCDF t) ^ 2) h2abs h4sq
    rw [habs, hpow] at hcs
    exact lt_of_lt_of_le (sq_pos_of_pos hI2_pos) hcs
  have hI4_le : ∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n ≤ 9 * v ^ 2 / (n : ℝ) ^ 2 := by
    calc ∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n
        ≤ (v + 3 * (n : ℝ) * v ^ 2) / (n : ℝ) ^ 3 := empCDF_fourth_moment_le hn t
      _ ≤ (6 * (n : ℝ) * v ^ 2 + 3 * (n : ℝ) * v ^ 2) / (n : ℝ) ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = 9 * v ^ 2 / (n : ℝ) ^ 2 := by field_simp; ring
  have hsqrt4 : Real.sqrt (∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n) ≤ 3 * v / (n : ℝ) := by
    calc Real.sqrt (∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n)
        ≤ Real.sqrt (9 * v ^ 2 / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hI4_le
      _ = Real.sqrt ((3 * v / (n : ℝ)) ^ 2) := by congr 1; ring
      _ = 3 * v / (n : ℝ) := Real.sqrt_sq (by positivity)
  have h4th := fourth_moment_lower_bound h1 h2 h4 hI2_pos hI4_pos
  rw [hI2] at h4th
  have hsqrtv : (3 / 8 : ℝ) ≤ Real.sqrt v := by
    calc (3 / 8 : ℝ) = Real.sqrt ((3 / 8 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt v := Real.sqrt_le_sqrt (by nlinarith)
  have hstep :
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤
        (v / (n : ℝ)) * Real.sqrt (v / (n : ℝ)) /
          Real.sqrt (∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n) := by
    calc (1 / 8 : ℝ) / Real.sqrt (n : ℝ)
        ≤ (Real.sqrt v / 3) / Real.sqrt (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          linarith
      _ = (v / (n : ℝ)) * (Real.sqrt v / Real.sqrt (n : ℝ)) / (3 * v / (n : ℝ)) := by
          have hv0 : v ≠ 0 := ne_of_gt hv_pos
          have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp
      _ = (v / (n : ℝ)) * Real.sqrt (v / (n : ℝ)) / (3 * v / (n : ℝ)) := by
          rw [Real.sqrt_div (le_of_lt hv_pos)]
      _ ≤ (v / (n : ℝ)) * Real.sqrt (v / (n : ℝ)) /
            Real.sqrt (∫ x, (empCDF x t - gaussCDF t) ^ 4 ∂gaussPi n) := by
          refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hI4_pos) hsqrt4
  exact le_trans hstep h4th

private lemma lower_bound_1d {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp x ∂gaussPi n := by
  rw [(W1emp_integrable_and_swap hn).2]
  have hF_meas : Measurable (fun p : (Fin n → ℝ) × ℝ => |empCDF p.1 p.2 - gaussCDF p.2|) := by
    have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => empCDF p.1 p.2) := by
      unfold empCDF
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
      exact measurable_const.ite
        (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_snd).measurableSet
        measurable_const
    exact (h1.sub (measurable_gaussCDF.comp measurable_snd)).abs
  have hint_t : Integrable (fun t : ℝ => ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n) volume := by
    refine (integrable_sqrt_gaussCDF.div_const (Real.sqrt (n : ℝ))).mono'
      (hF_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact empCDF_first_moment_le hn t
  have h1 : ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), ((1 / 8 : ℝ) / Real.sqrt (n : ℝ)) ≤
      ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint_t.integrableOn measurableSet_Icc
      (fun t ht => empCDF_first_moment_ge_mid hn ht)
  have hconst :
      ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), ((1 / 8 : ℝ) / Real.sqrt (n : ℝ)) =
        (1 / 8 : ℝ) / Real.sqrt (n : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    norm_num
  have h2 :
      ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n ≤
        ∫ t : ℝ, ∫ x, |empCDF x t - gaussCDF t| ∂gaussPi n :=
    setIntegral_le_integral hint_t
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
  linarith

/-! ### Section 5: Part 4 — Higher-Dimensional `ℝ^d` (`d ≥ 1`) Lower Bound -/

private lemma norm_toLp2_le_sum {d : ℕ} (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ ∑ j : Fin d, |w j| := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (∑ j : Fin d, |w j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ j : Fin d, ‖WithLp.toLp 2 w j‖ ^ 2 = |w j| ^ 2 := by
      intro j; simp [Real.norm_eq_abs]
    simp_rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => abs_nonneg (w j))
  calc ‖WithLp.toLp 2 w‖ = Real.sqrt (‖WithLp.toLp 2 w‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ j : Fin d, |w j|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ j : Fin d, |w j| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma integrable_norm_gaussD (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖) (gaussD d) := by
  unfold gaussD
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable (measurable_toLp2 d).aemeasurable]
  have hsum : Integrable (fun w : Fin d → ℝ => ∑ j : Fin d, |w j|)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).integrable_comp_of_integrable
      integrable_id_gaussianReal.norm
  refine hsum.mono' (continuous_norm.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_toLp2_le_sum w

private lemma integrable_lip_gaussD {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith 1 f) : Integrable f (gaussD d) := by
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) => |f 0| + ‖v‖) (gaussD d) :=
    (integrable_const _).add (integrable_norm_gaussD d)
  refine hdom.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have hlip : |f v - f 0| ≤ ‖v‖ := by
    have := hf.dist_le_mul v 0
    simpa [Real.dist_eq, dist_zero_right] using this
  rw [Real.norm_eq_abs]
  calc |f v| = |(f v - f 0) + f 0| := by ring_nf
    _ ≤ |f v - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + ‖v‖ := by linarith

private lemma krD_term_le {n d : ℕ} (hn : 1 ≤ n) (x : Fin n × Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith 1 f) :
    |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
      ∫ v, f v ∂gaussD d| ≤
      (1 / (n : ℝ)) * (∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j))‖) +
      ∫ v, ‖v‖ ∂gaussD d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hshift :
      (1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
        ∫ v, f v ∂gaussD d =
      (1 / (n : ℝ)) * (∑ i : Fin n, (f (WithLp.toLp 2 (fun j => x (i, j))) - f 0)) -
        ∫ v, (f v - f 0) ∂gaussD d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub,
      integral_sub (integrable_lip_gaussD hf) (integrable_const (f 0)),
      integral_const, probReal_univ, one_smul]
    field_simp
    ring
  rw [hshift]
  have hlip : ∀ v : EuclideanSpace ℝ (Fin d), |f v - f 0| ≤ ‖v‖ := by
    intro v; simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul v 0
  have h1 : |(1 / (n : ℝ)) * ∑ i : Fin n, (f (WithLp.toLp 2 (fun j => x (i, j))) - f 0)| ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j))‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun i _ => hlip _)
  have h2 : |∫ v, (f v - f 0) ∂gaussD d| ≤ ∫ v, ‖v‖ ∂gaussD d := by
    calc |∫ v, (f v - f 0) ∂gaussD d|
        ≤ ∫ v, |f v - f 0| ∂gaussD d := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun v : EuclideanSpace ℝ (Fin d) => f v - f 0)
      _ ≤ ∫ v, ‖v‖ ∂gaussD d :=
          integral_mono ((integrable_lip_gaussD hf).sub (integrable_const _)).abs
            (integrable_norm_gaussD d) hlip
  calc |(1 / (n : ℝ)) * (∑ i : Fin n, (f (WithLp.toLp 2 (fun j => x (i, j))) - f 0)) -
          ∫ v, (f v - f 0) ∂gaussD d|
      ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (f (WithLp.toLp 2 (fun j => x (i, j))) - f 0)| +
          |∫ v, (f v - f 0) ∂gaussD d| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

private lemma W1empD_bddAbove {n d : ℕ} (hn : 1 ≤ n) (x : Fin n × Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f ∧
      r = |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
            ∫ v, f v ∂gaussD d|} := by
  refine ⟨(1 / (n : ℝ)) * (∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j))‖) +
      ∫ v, ‖v‖ ∂gaussD d, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact krD_term_le hn x hf

private lemma W1empD_nonempty (n d : ℕ) (x : Fin n × Fin d → ℝ) :
    {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f ∧
      r = |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
            ∫ v, f v ∂gaussD d|}.Nonempty := by
  refine ⟨0, fun _ => 0, LipschitzWith.const 0 |>.weaken zero_le_one, ?_⟩
  simp

private lemma W1emp_le_W1empD {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (x : Fin n × Fin d → ℝ) :
    W1emp (fun i => x (i, ⟨0, hd⟩)) ≤ W1empD x := by
  obtain ⟨g, hg_lip, hg_eq⟩ := kr_attainment hn (fun i => x (i, ⟨0, hd⟩))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun v => g (v ⟨0, hd⟩)
  have hf_lip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simp only [NNReal.coe_one, one_mul, f]
    have h1 := hg_lip.dist_le_mul (u ⟨0, hd⟩) (v ⟨0, hd⟩)
    simp only [NNReal.coe_one, one_mul] at h1
    have h2 : dist (u ⟨0, hd⟩) (v ⟨0, hd⟩) ≤ dist u v := by
      rw [dist_eq_norm, dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) ⟨0, hd⟩
    exact le_trans h1 h2
  have hf_int : ∫ v, f v ∂gaussD d = ∫ y, g y ∂gaussianReal 0 1 := by
    unfold gaussD
    rw [integral_map (measurable_toLp2 d).aemeasurable hf_lip.continuous.aestronglyMeasurable]
    have hcomp : (fun w : Fin d → ℝ => f (WithLp.toLp 2 w)) =
        fun w => g (w ⟨0, hd⟩) := by ext w; rfl
    rw [hcomp]
    have hmp := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨0, hd⟩
    have heq := integral_map (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1))
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_lip.continuous.aestronglyMeasurable)
    rw [hmp.map_eq] at heq
    exact heq.symm
  have hWnn : 0 ≤ W1emp (fun i => x (i, ⟨0, hd⟩)) :=
    integral_nonneg (fun _ => abs_nonneg _)
  unfold W1empD
  refine le_csSup (W1empD_bddAbove hn x) ⟨f, hf_lip, ?_⟩
  rw [hf_int]
  have hsum : (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) =
      ∑ i : Fin n, g (x (i, ⟨0, hd⟩)) := rfl
  rw [hsum, hg_eq, abs_of_nonneg hWnn]

private lemma measurePreserving_proj0 (n d : ℕ) (hd : 1 ≤ d) :
    MeasurePreserving (fun (x : Fin n × Fin d → ℝ) (i : Fin n) => x (i, ⟨0, hd⟩))
      (gaussPiD n d) (gaussPi n) := by
  have hmeas : Measurable (fun (x : Fin n × Fin d → ℝ) (i : Fin n) => x (i, ⟨0, hd⟩)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (i, (⟨0, hd⟩ : Fin d))
  refine ⟨hmeas, ?_⟩
  have hind_all : iIndepFun (fun q (x : Fin n × Fin d → ℝ) => x q) (gaussPiD n d) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hinj : Function.Injective (fun i : Fin n => (i, (⟨0, hd⟩ : Fin d))) := by
    intro i j h; simpa using h
  have hind_sub : iIndepFun (fun i (x : Fin n × Fin d → ℝ) => x (i, ⟨0, hd⟩)) (gaussPiD n d) :=
    hind_all.precomp hinj
  rw [hind_sub.map_fun_eq_pi_map (fun i => (measurable_pi_apply (i, (⟨0, hd⟩ : Fin d))).aemeasurable)]
  unfold gaussPi
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n × Fin d => gaussianReal 0 1) (i, ⟨0, hd⟩)).map_eq

private lemma continuous_W1empD {n d : ℕ} (hn : 1 ≤ n) :
    Continuous (W1empD (n := n) (d := d)) := by
  have hbound : ∀ x y : Fin n × Fin d → ℝ,
      |W1empD x - W1empD y| ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j) - y (i, j))‖ := by
    have hone_side : ∀ x y : Fin n × Fin d → ℝ,
        W1empD x - W1empD y ≤
          (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j) - y (i, j))‖ := by
      intro x y
      rw [sub_le_iff_le_add]
      refine csSup_le (W1empD_nonempty n d x) ?_
      rintro r ⟨f, hf, rfl⟩
      have hfy :
          |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => y (i, j)))) -
            ∫ v, f v ∂gaussD d| ≤ W1empD y :=
        le_csSup (W1empD_bddAbove hn y) ⟨f, hf, rfl⟩
      have hdiff :
          |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
            (1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => y (i, j))))| ≤
          (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j) - y (i, j))‖ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        have hsub_lp :
            WithLp.toLp 2 (fun j : Fin d => x (i, j)) - WithLp.toLp 2 (fun j : Fin d => y (i, j)) =
              WithLp.toLp 2 (fun j : Fin d => x (i, j) - y (i, j)) := by
          ext j; rfl
        have hdist := hf.dist_le_mul (WithLp.toLp 2 (fun j => x (i, j)))
          (WithLp.toLp 2 (fun j => y (i, j)))
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hsub_lp] at hdist
        exact hdist
      have htri := abs_sub_abs_le_abs_sub
        ((1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) - ∫ v, f v ∂gaussD d)
        ((1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => y (i, j)))) - ∫ v, f v ∂gaussD d)
      simp only [sub_sub_sub_cancel_right] at htri
      linarith
    intro x y
    rw [abs_le]
    refine ⟨?_, hone_side x y⟩
    have hsym := hone_side y x
    have hnorm_sym : ∀ i : Fin n,
        ‖WithLp.toLp 2 (fun j => y (i, j) - x (i, j))‖ =
          ‖WithLp.toLp 2 (fun j => x (i, j) - y (i, j))‖ := by
      intro i
      have : WithLp.toLp 2 (fun j => y (i, j) - x (i, j)) =
          -(WithLp.toLp 2 (fun j => x (i, j) - y (i, j))) := by
        ext j; simp
      rw [this, norm_neg]
    simp_rw [hnorm_sym] at hsym
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  have hcont_rhs : Continuous (fun y : Fin n × Fin d → ℝ =>
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j) - y (i, j))‖) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
    refine continuous_norm.comp ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp ?_)
    exact continuous_pi fun j => continuous_const.sub (continuous_apply (i, j))
  have h0 : (1 / (n : ℝ)) * ∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j) - x (i, j))‖ = 0 := by
    have hzero : WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ)) = 0 := by ext j; rfl
    simp [hzero]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont_rhs x ε hε
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hlt := hδ y hy
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact lt_of_le_of_lt (hbound x y) hlt

private lemma integrable_W1empD {n d : ℕ} (hn : 1 ≤ n) :
    Integrable (W1empD (n := n) (d := d)) (gaussPiD n d) := by
  have hdom : Integrable
      (fun x : Fin n × Fin d → ℝ =>
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin d, |x (i, j)|) + ∫ v, ‖v‖ ∂gaussD d)
      (gaussPiD n d) := by
    refine Integrable.add ?_ (integrable_const _)
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => ?_).const_mul (1 / (n : ℝ))
    exact (measurePreserving_eval (fun _ : Fin n × Fin d => gaussianReal 0 1) (i, j)).integrable_comp_of_integrable
      integrable_id_gaussianReal.norm
  refine hdom.mono' (continuous_W1empD hn).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ W1empD x := by
    unfold W1empD
    exact le_csSup (W1empD_bddAbove hn x)
      ⟨(fun _ => 0), LipschitzWith.const 0 |>.weaken zero_le_one, by simp⟩
  rw [Real.norm_of_nonneg hnn]
  calc W1empD x
      ≤ (1 / (n : ℝ)) * (∑ i : Fin n, ‖WithLp.toLp 2 (fun j => x (i, j))‖) +
          ∫ v, ‖v‖ ∂gaussD d := by
        refine csSup_le (W1empD_nonempty n d x) ?_
        rintro r ⟨f, hf, rfl⟩
        exact krD_term_le hn x hf
    _ ≤ (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin d, |x (i, j)|) + ∫ v, ‖v‖ ∂gaussD d := by
        gcongr with i _
        exact norm_toLp2_le_sum (fun j => x (i, j))

private lemma part4_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (∀ x : Fin n × Fin d → ℝ, W1emp (fun i => x (i, ⟨0, hd⟩)) ≤ W1empD x) ∧
    (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp (fun i => x (i, ⟨0, hd⟩)) ∂gaussPiD n d ∧
    (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1empD x ∂gaussPiD n d := by
  have hmp := measurePreserving_proj0 n d hd
  have hW_int := (W1emp_integrable_and_swap hn).1
  have hproj_eq :
      ∫ x, W1emp (fun i => x (i, ⟨0, hd⟩)) ∂gaussPiD n d = ∫ x, W1emp x ∂gaussPi n := by
    have heq := integral_map (μ := gaussPiD n d) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hW_int.aestronglyMeasurable)
    rw [hmp.map_eq] at heq
    exact heq.symm
  have hproj_int : Integrable (fun x : Fin n × Fin d → ℝ => W1emp (fun i => x (i, ⟨0, hd⟩)))
      (gaussPiD n d) :=
    hmp.integrable_comp_of_integrable hW_int
  have hlow : (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤
      ∫ x, W1emp (fun i => x (i, ⟨0, hd⟩)) ∂gaussPiD n d := by
    rw [hproj_eq]
    exact lower_bound_1d hn
  refine ⟨fun x => W1emp_le_W1empD hn hd x, hlow, ?_⟩
  exact le_trans hlow (integral_mono hproj_int (integrable_W1empD hn)
    (fun x => W1emp_le_W1empD hn hd x))

end OMA.P_mo_397615

open OMA.S_mo_397615 OMA.P_mo_397615 in
theorem OMA.solution : type_of% @OMA.S_mo_397615.main := by
  refine ⟨?_, integrable_sqrt_gaussCDF, integral_sqrt_gaussCDF_pos,
    integral_sqrt_gaussCDF_le, ?_, ?_, ?_⟩
  · intro n hn x
    exact ⟨integrable_empCDF_sub_gaussCDF hn x,
      fun f hf => kr_upper_bound hn x hf,
      kr_attainment hn x⟩
  · intro n hn
    exact bobkov_ledoux_upper_bound hn
  · intro n hn
    exact lower_bound_1d hn
  · intro n d hn hd
    exact part4_lower_bound hn hd
