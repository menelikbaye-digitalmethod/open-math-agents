import OMAStatements.S_arxiv_2611_19589

/-!
# Disproof of global-null least-favorability (arXiv:2611.19589)

Refutes `OMA.S_arxiv_2611_19589.main` in dimension K = 8 at small nominal level
`q = stdNormalCDF (-160)`:
1. Under any 8 x 8 correlation matrix S, partitioning Fin 8 into connected components of edges
   with correlation > 48/49 gives nonnegative correlations within each component (via Gram vectors
   from `CFC.sqrt S` and the triangle inequality) and correlation <= 48/49 across components.
2. Applying the Gaussian PRDS Simes inequality (via `HasGaussianLaw.indepFun_of_covariance_eval`
   and Abel telescoping) to each component and a 1D Gaussian pair tail bound + Mills ratio across
   components bounds `simesProb 8 q S < 21/20 * q` uniformly over all 8 x 8 correlation matrices.
3. The rank-1 mixed-null construction with 6 true nulls `(U, U, U, 1 - U, 1 - U, 1 - U)` and 2
   step alternatives `A_1, A_2` achieves `bhFDR 8 q S_ex I_0 a >= 21/20 * q`.
-/

namespace OMA.P_arxiv_2611_19589

open OMA.S_arxiv_2611_19589
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ## Section 1: Standard Normal CDF and Mills Ratio Bounds -/

private noncomputable def stdNormalTail (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ici x)

private lemma gaussianReal_std_symm :
    (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  have h := gaussianReal_map_linearMap (μ := 0) (v := 1) (-LinearMap.id)
  have hfun : (⇑(-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = Neg.neg := rfl
  rw [hfun] at h
  simpa using h

private lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = stdNormalTail x := by
  unfold stdNormalCDF stdNormalTail
  have hpre : Neg.neg ⁻¹' Set.Iic (-x) = Set.Ici x := by
    ext z; simp
  conv_lhs => rw [← gaussianReal_std_symm]
  rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre]
  rfl

private lemma stdNormalCDF_add_tail (x : ℝ) : stdNormalCDF x + stdNormalTail x = 1 := by
  unfold stdNormalCDF stdNormalTail
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hdisj1 : Disjoint (Set.Iic x) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun z hz1 hz2 => not_lt_of_ge (Set.mem_Iic.mp hz1) (Set.mem_Ioi.mp hz2)
  have hu1 : (gaussianReal 0 1).real (Set.Iic x) + (gaussianReal 0 1).real (Set.Ioi x) = 1 := by
    rw [← measureReal_union hdisj1 measurableSet_Ioi, Set.Iic_union_Ioi, Measure.real_def,
      measure_univ, ENNReal.toReal_one]
  have hdisj2 : Disjoint (Set.Ioi x) {x} :=
    Set.disjoint_left.mpr fun z hz1 hz2 => hz1.ne' (Set.mem_singleton_iff.mp hz2)
  have hu2 : (gaussianReal 0 1).real (Set.Ici x) = (gaussianReal 0 1).real (Set.Ioi x) := by
    rw [← Set.Ioi_union_left, measureReal_union hdisj2 (measurableSet_singleton x)]
    simp only [Measure.real_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  linarith

private lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h1 := stdNormalCDF_neg 0
  have h2 := stdNormalCDF_add_tail 0
  rw [neg_zero] at h1
  linarith

private lemma stdNormalCDF_mono : Monotone stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hab)

private lemma stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := by
  unfold stdNormalCDF
  exact MeasureTheory.measureReal_nonneg

private lemma stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := by
  unfold stdNormalCDF
  exact measureReal_le_one

private lemma stdNormalTail_eq_integral (x : ℝ) :
    stdNormalTail x = ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
  unfold stdNormalTail
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hioi : (gaussianReal 0 1).real (Set.Ici x) = (gaussianReal 0 1).real (Set.Ioi x) := by
    rw [← Set.Ioi_union_left, measureReal_union]
    · simp [Measure.real_def]
    · exact Set.disjoint_left.mpr fun z hz1 hz2 => (hz1.ne' (Set.mem_singleton_iff.mp hz2))
    · exact measurableSet_singleton x
  rw [hioi, Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi x)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t _ =>
    gaussianPDFReal_nonneg 0 1 t)

private lemma stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
  unfold stdNormalCDF
  rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ =>
    gaussianPDFReal_nonneg 0 1 t)

private lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  have hdiff : stdNormalCDF b - stdNormalCDF a = (gaussianReal 0 1).real (Set.Ioc a b) := by
    unfold stdNormalCDF
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => not_lt_of_ge hz1 hz2.1
    have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
      ext z
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (h | ⟨_, h2⟩)
        · exact h.trans hab.le
        · exact h2
      · intro h
        exact (le_or_gt z a).imp id fun hgt => ⟨hgt, h⟩
    rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
    ring
  have hsub : Set.Icc ((a + b) / 2) b ⊆ Set.Ioc a b := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hpos : 0 < (gaussianReal 0 1).real (Set.Icc ((a + b) / 2) b) := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero _,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun t _ =>
        gaussianPDFReal_nonneg 0 1 t)]
    have hcont : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    have hint : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc ((a + b) / 2) b) volume :=
      hcont.continuousOn.integrableOn_Icc
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t) hint]
    have hsupp : Set.Icc ((a + b) / 2) b ⊆ Function.support (gaussianPDFReal 0 1) :=
      fun t _ => (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
    rw [Set.inter_eq_self_of_subset_right hsupp, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hle : (gaussianReal 0 1).real (Set.Icc ((a + b) / 2) b) ≤
      (gaussianReal 0 1).real (Set.Ioc a b) :=
    measureReal_mono hsub
  linarith

private lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  by_contra h
  push Not at h
  have h0 : stdNormalCDF x = 0 := le_antisymm h (stdNormalCDF_nonneg x)
  have hlt : stdNormalCDF (x - 1) < stdNormalCDF x := stdNormalCDF_strictMono (by linarith)
  linarith [stdNormalCDF_nonneg (x - 1)]

private lemma stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  have h := stdNormalCDF_add_tail x
  rw [← stdNormalCDF_neg] at h
  linarith [stdNormalCDF_pos (-x)]

private lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  rw [continuous_iff_seqContinuous]
  intro u x₀ hu
  change Tendsto (fun n => stdNormalCDF (u n)) atTop (nhds (stdNormalCDF x₀))
  have h_eq : stdNormalCDF = fun x => ∫ t, (Set.Iic x).indicator (gaussianPDFReal 0 1) t := by
    ext x
    rw [stdNormalCDF_eq_integral, integral_indicator measurableSet_Iic]
  rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (gaussianPDFReal 0 1)
    (fun n => ((integrable_gaussianPDFReal 0 1).aestronglyMeasurable.indicator measurableSet_Iic))
    (integrable_gaussianPDFReal 0 1) ?_ ?_
  · intro n
    refine ae_of_all _ fun t => ?_
    simp only [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs
    · exact le_of_eq (abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t))
    · rw [abs_zero]
      exact gaussianPDFReal_nonneg 0 1 t
  · have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x₀ := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with t ht
    by_cases hlt : t < x₀
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually (eventually_gt_nhds hlt)] with n hn
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hn.le),
        Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le)]
    · have hgt : x₀ < t := lt_of_le_of_ne (not_lt.mp hlt) ht.symm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually (eventually_lt_nhds hgt)] with n hn
      rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt hn)),
        Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt hgt))]

private lemma stdNormalCDF_tendsto_zero : Tendsto stdNormalCDF atBot (nhds 0) := by
  have h_eq : stdNormalCDF = fun x => ∫ t, (Set.Iic x).indicator (gaussianPDFReal 0 1) t := by
    ext x
    rw [stdNormalCDF_eq_integral, integral_indicator measurableSet_Iic]
  rw [h_eq]
  suffices h : Tendsto (fun x => ∫ t, (Set.Iic x).indicator (gaussianPDFReal 0 1) t)
      atBot (nhds (∫ _ : ℝ, (0 : ℝ))) by
    simpa [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (gaussianPDFReal 0 1)
    (Eventually.of_forall fun x =>
      (integrable_gaussianPDFReal 0 1).aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun x => ae_of_all _ fun t => ?_)
    (integrable_gaussianPDFReal 0 1) ?_
  · simp only [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs
    · exact le_of_eq (abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t))
    · rw [abs_zero]
      exact gaussianPDFReal_nonneg 0 1 t
  · refine ae_of_all _ fun t => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot t] with x hx
    rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt hx))]

private lemma stdNormalCDF_tendsto_one : Tendsto stdNormalCDF atTop (nhds 1) := by
  have h : (fun x => 1 - stdNormalCDF (-x)) = stdNormalCDF := by
    ext x
    have := stdNormalCDF_add_tail x
    rw [← stdNormalCDF_neg] at this
    linarith
  rw [← h]
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (stdNormalCDF_tendsto_zero.comp tendsto_neg_atTop_atBot)
  simpa using h1

private lemma stdNormalCDF_exists_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ x : ℝ, stdNormalCDF x = c := by
  obtain ⟨a, ha⟩ := (stdNormalCDF_tendsto_zero.eventually (eventually_lt_nhds hc0)).exists
  obtain ⟨b, hb⟩ := (stdNormalCDF_tendsto_one.eventually (eventually_gt_nhds hc1)).exists
  exact intermediate_value_univ a b stdNormalCDF_continuous ⟨ha.le, hb.le⟩

private lemma gaussianReal_prob_cdf_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (gaussianReal 0 1).real {z : ℝ | stdNormalCDF z ≤ c} = c := by
  obtain ⟨x, hx⟩ := stdNormalCDF_exists_eq hc0 hc1
  have hset : {z : ℝ | stdNormalCDF z ≤ c} = Set.Iic x := by
    ext z
    simp [← hx, stdNormalCDF_strictMono.le_iff_le]
  rw [hset]
  exact hx

private lemma gaussianReal_prob_cdf_lt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (gaussianReal 0 1).real {z : ℝ | stdNormalCDF z < c} = c := by
  obtain ⟨x, hx⟩ := stdNormalCDF_exists_eq hc0 hc1
  have hset : {z : ℝ | stdNormalCDF z < c} = Set.Iio x := by
    ext z
    simp [← hx, stdNormalCDF_strictMono.lt_iff_lt]
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsing : (gaussianReal 0 1).real {x} = 0 := by
    rw [Measure.real_def, measure_singleton, ENNReal.toReal_zero]
  have hdisj : Disjoint (Set.Iio x) {x} :=
    Set.disjoint_left.mpr fun z hz1 hz2 => hz1.ne (Set.mem_singleton_iff.mp hz2)
  have hu := measureReal_union (μ := gaussianReal 0 1) hdisj (measurableSet_singleton x)
  rw [Set.Iio_union_right] at hu
  unfold stdNormalCDF at hx
  rw [hset]
  linarith [hu, hsing, hx]

private lemma gaussianReal_prob_cdf_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (gaussianReal 0 1).real {z : ℝ | a < stdNormalCDF z ∧ stdNormalCDF z ≤ b} = b - a := by
  have hsub : {z : ℝ | stdNormalCDF z ≤ a} ⊆ {z : ℝ | stdNormalCDF z ≤ b} :=
    fun z hz => hz.trans hab
  have hm_a : MeasurableSet {z : ℝ | stdNormalCDF z ≤ a} :=
    stdNormalCDF_continuous.measurable measurableSet_Iic
  have hdiff : {z : ℝ | a < stdNormalCDF z ∧ stdNormalCDF z ≤ b} =
      {z : ℝ | stdNormalCDF z ≤ b} \ {z : ℝ | stdNormalCDF z ≤ a} := by
    ext z; simp [and_comm, not_le]
  rw [hdiff, measureReal_sdiff hsub hm_a, gaussianReal_prob_cdf_le (ha.trans_le hab) hb,
    gaussianReal_prob_cdf_le ha (hab.trans_lt hb)]

private lemma gaussianReal_prob_cdf_Ico {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (gaussianReal 0 1).real {z : ℝ | a ≤ stdNormalCDF z ∧ stdNormalCDF z < b} = b - a := by
  have hsub : {z : ℝ | stdNormalCDF z < a} ⊆ {z : ℝ | stdNormalCDF z < b} :=
    fun z hz => hz.trans_le hab
  have hm_a : MeasurableSet {z : ℝ | stdNormalCDF z < a} :=
    stdNormalCDF_continuous.measurable measurableSet_Iio
  have hdiff : {z : ℝ | a ≤ stdNormalCDF z ∧ stdNormalCDF z < b} =
      {z : ℝ | stdNormalCDF z < b} \ {z : ℝ | stdNormalCDF z < a} := by
    ext z; simp [and_comm, not_lt]
  rw [hdiff, measureReal_sdiff hsub hm_a, gaussianReal_prob_cdf_lt (ha.trans_le hab) hb,
    gaussianReal_prob_cdf_lt ha (hab.trans_lt hb)]

private lemma gaussianPDFReal_std_def (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp [NNReal.coe_one, sub_zero, mul_one, neg_div]

private lemma hasDerivAt_neg_gaussianPDFReal (t : ℝ) :
    HasDerivAt (fun s => -gaussianPDFReal 0 1 s) (t * gaussianPDFReal 0 1 t) t := by
  have hfun : (fun s => -gaussianPDFReal 0 1 s) =
      fun s => -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2 / 2))) := by
    ext s; rw [gaussianPDFReal_std_def, neg_div]
  rw [hfun, gaussianPDFReal_std_def]
  have hd : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
    (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
  refine ((hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg).congr_deriv ?_
  rw [neg_div]
  ring

private lemma tendsto_gaussianPDFReal_atTop :
    Tendsto (fun t => gaussianPDFReal 0 1 t) atTop (nhds 0) := by
  have hfun : (fun t => gaussianPDFReal 0 1 t) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t; exact gaussianPDFReal_std_def t
  rw [hfun, show (0 : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ * 0 by ring]
  refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
  have ht2 : Tendsto (fun t : ℝ => -t + 1 / 2) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
  refine tendsto_atBot_mono (fun t => ?_) ht2
  have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
  linarith

private lemma mills_upper {x : ℝ} (hx : 0 < x) :
    stdNormalTail x ≤ gaussianPDFReal 0 1 x / x := by
  rw [stdNormalTail_eq_integral]
  have hint_rhs : ∫ t in Set.Ioi x, (t / x) * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 x / x := by
    have hderiv : ∀ t ∈ Set.Ioi x,
        HasDerivAt (fun s => -gaussianPDFReal 0 1 s / x) ((t / x) * gaussianPDFReal 0 1 t) t := by
      intro t _
      exact ((hasDerivAt_neg_gaussianPDFReal t).div_const x).congr_deriv (by ring)
    have hcont : ContinuousWithinAt (fun s => -gaussianPDFReal 0 1 s / x) (Set.Ici x) x := by
      have : Continuous (fun s => -gaussianPDFReal 0 1 s / x) := by
        have hg : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
        exact (hg.neg).div_const x
      exact this.continuousWithinAt
    have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ (t / x) * gaussianPDFReal 0 1 t := by
      intro t ht
      exact mul_nonneg (div_nonneg (hx.le.trans ht.le) hx.le) (gaussianPDFReal_nonneg 0 1 t)
    have htend : Tendsto (fun s => -gaussianPDFReal 0 1 s / x) atTop (nhds 0) := by
      simpa using tendsto_gaussianPDFReal_atTop.neg.div_const x
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend]
    ring
  rw [← hint_rhs]
  have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi x) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hcont_t : Continuous (fun t : ℝ => (t / x) * gaussianPDFReal 0 1 t) :=
    (continuous_id.div_const x).mul (by unfold gaussianPDFReal; fun_prop)
  have hint_t : IntegrableOn (fun t => (t / x) * gaussianPDFReal 0 1 t) (Set.Ioi x) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l := atTop) (b := fun b : ℝ => b)
      (gaussianPDFReal 0 1 x / x) x
      (fun b => hcont_t.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_id ?_
    have hderiv : ∀ t ∈ Set.Ici x,
        HasDerivAt (fun s => -gaussianPDFReal 0 1 s / x) ((t / x) * gaussianPDFReal 0 1 t) t := by
      intro t _
      exact ((hasDerivAt_neg_gaussianPDFReal t).div_const x).congr_deriv (by ring)
    have h_eq : ∀ b ≥ x, ∫ t in x..b, ‖(t / x) * gaussianPDFReal 0 1 t‖ =
        -gaussianPDFReal 0 1 b / x - (-gaussianPDFReal 0 1 x / x) := by
      intro b hb
      rw [intervalIntegral.integral_of_le hb]
      have hpos : ∀ t ∈ Set.Ioc x b,
          ‖(t / x) * gaussianPDFReal 0 1 t‖ = (t / x) * gaussianPDFReal 0 1 t := by
        intro t ht
        exact abs_of_nonneg (mul_nonneg (div_nonneg (hx.le.trans ht.1.le) hx.le)
          (gaussianPDFReal_nonneg 0 1 t))
      rw [setIntegral_congr_fun measurableSet_Ioc hpos, ← intervalIntegral.integral_of_le hb]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (by
          rcases Set.mem_uIcc.mp ht with h | h
          · exact h.1
          · exact hb.trans h.1))
        (hcont_t.intervalIntegrable x b)
    have htend : Tendsto (fun b => -gaussianPDFReal 0 1 b / x - (-gaussianPDFReal 0 1 x / x))
        atTop (nhds (gaussianPDFReal 0 1 x / x)) := by
      have ht0 := (tendsto_gaussianPDFReal_atTop.neg.div_const x).sub
        (tendsto_const_nhds (x := -gaussianPDFReal 0 1 x / x))
      simpa [neg_div, neg_neg] using ht0
    exact htend.congr' (by filter_upwards [eventually_ge_atTop x] with b hb; exact (h_eq b hb).symm)
  refine setIntegral_mono_on hint_g hint_t measurableSet_Ioi fun t ht => ?_
  have ht_ge : 1 ≤ t / x := (one_le_div hx).mpr ht.le
  exact le_mul_of_one_le_left (gaussianPDFReal_nonneg 0 1 t) ht_ge

private lemma mills_lower {x : ℝ} (hx : 0 < x) :
    (x / (1 + x ^ 2)) * gaussianPDFReal 0 1 x ≤ stdNormalTail x := by
  rw [stdNormalTail_eq_integral]
  have hderiv : ∀ t ∈ Set.Ioi x,
      HasDerivAt (fun s => -gaussianPDFReal 0 1 s / s)
        ((1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hx.trans ht).ne'
    exact ((hasDerivAt_neg_gaussianPDFReal t).div (hasDerivAt_id t) ht0).congr_deriv (by
      dsimp; field_simp; ring)
  have hcont : ContinuousWithinAt (fun s => -gaussianPDFReal 0 1 s / s) (Set.Ici x) x := by
    have hg : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    exact (hg.neg.continuousWithinAt).div continuousWithinAt_id hx.ne'
  have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ (1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t := by
    intro t _
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 t)
  have htend : Tendsto (fun s => -gaussianPDFReal 0 1 s / s) atTop (nhds 0) := by
    simpa using tendsto_gaussianPDFReal_atTop.neg.div_atTop tendsto_id
  have hint_lhs : ∫ t in Set.Ioi x, (1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 x / x := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend]
    ring
  have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi x) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_rhs : IntegrableOn (fun t => (1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t) (Set.Ioi x) volume :=
    hint_g.const_mul (1 + 1 / x ^ 2)
  have hcont_on : ContinuousOn (fun t => (1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t) (Set.Ioi x) := by
    refine ContinuousOn.mul
      (continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
        fun t ht => pow_ne_zero 2 (hx.trans ht).ne')) ?_
    exact (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 1)).continuousOn
  have hint_mid : IntegrableOn (fun t => (1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t) (Set.Ioi x) volume := by
    refine hint_rhs.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : x < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ht')]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
    have hsq : x ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht'.le
    gcongr
  have hle : ∫ t in Set.Ioi x, (1 + 1 / t ^ 2) * gaussianPDFReal 0 1 t ≤
      ∫ t in Set.Ioi x, (1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t := by
    refine setIntegral_mono_on hint_mid hint_rhs measurableSet_Ioi fun t ht => ?_
    have ht' : x < t := ht
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
    have hsq : x ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht'.le
    gcongr
  rw [hint_lhs, integral_const_mul] at hle
  rw [show (1 + 1 / x ^ 2) = (1 + x ^ 2) / x ^ 2 by field_simp; ring] at hle
  calc (x / (1 + x ^ 2)) * gaussianPDFReal 0 1 x
      = (x ^ 2 / (1 + x ^ 2)) * (gaussianPDFReal 0 1 x / x) := by field_simp
    _ ≤ (x ^ 2 / (1 + x ^ 2)) * (((1 + x ^ 2) / x ^ 2) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by field_simp

private lemma mills_ratio_bound {t c : ℝ} (ht : 1 ≤ t) (hc : 1 ≤ c) :
    stdNormalTail (c * t) ≤ 2 * Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * stdNormalTail t := by
  have ht0 : 0 < t := by linarith
  have hct0 : 0 < c * t := mul_pos (by linarith) ht0
  have hup := mills_upper hct0
  have hlo := mills_lower ht0
  have hpdf : gaussianPDFReal 0 1 (c * t) =
      Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * gaussianPDFReal 0 1 t := by
    rw [gaussianPDFReal_std_def, gaussianPDFReal_std_def]
    rw [show -((c * t) ^ 2) / 2 = -((c ^ 2 - 1) * t ^ 2 / 2) + (-t ^ 2 / 2) by ring, Real.exp_add]
    ring
  rw [hpdf] at hup
  have hcoef : (1 + t ^ 2) / (c * t ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos (by linarith) (sq_pos_of_pos ht0))]
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  have hstep : gaussianPDFReal 0 1 t ≤ ((1 + t ^ 2) / t) * stdNormalTail t := by
    calc gaussianPDFReal 0 1 t
        = ((1 + t ^ 2) / t) * ((t / (1 + t ^ 2)) * gaussianPDFReal 0 1 t) := by field_simp
      _ ≤ ((1 + t ^ 2) / t) * stdNormalTail t := mul_le_mul_of_nonneg_left hlo (by positivity)
  calc stdNormalTail (c * t)
      ≤ (Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * gaussianPDFReal 0 1 t) / (c * t) := hup
    _ ≤ (Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * (((1 + t ^ 2) / t) * stdNormalTail t)) / (c * t) := by
        gcongr
    _ = ((1 + t ^ 2) / (c * t ^ 2)) * Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * stdNormalTail t := by
        field_simp
    _ ≤ 2 * Real.exp (-((c ^ 2 - 1) * t ^ 2 / 2)) * stdNormalTail t := by
        gcongr
        exact MeasureTheory.measureReal_nonneg

/-! ## Section 2: BH Combinatorics and Gaussian PRDS Simes Inequality -/

private noncomputable def bhRejectionsAux (m : ℕ) (α : ℝ) (p : Fin m → ℝ) : ℕ :=
  ((Finset.range (m + 1)).filter
    (fun r : ℕ => r ≤ (Finset.univ.filter (fun i : Fin m => p i ≤ (r : ℝ) * α)).card)).sup id

private lemma bhRejections_eq_aux (K : ℕ) (q : ℝ) (p : Fin K → ℝ) :
    bhRejections K q p = bhRejectionsAux K (q / K) p := by
  unfold bhRejections bhRejectionsAux
  simp_rw [mul_div_assoc]

private lemma bhRejectionsAux_le (m : ℕ) (α : ℝ) (p : Fin m → ℝ) :
    bhRejectionsAux m α p ≤ m := by
  unfold bhRejectionsAux
  refine Finset.sup_le fun r hr => ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)

private lemma bhRejectionsAux_mem {m : ℕ} {α : ℝ} {p : Fin m → ℝ} :
    bhRejectionsAux m α p ≤ (Finset.univ.filter
      (fun i : Fin m => p i ≤ (bhRejectionsAux m α p : ℝ) * α)).card := by
  unfold bhRejectionsAux
  set S := (Finset.range (m + 1)).filter
    (fun r : ℕ => r ≤ (Finset.univ.filter (fun i : Fin m => p i ≤ (r : ℝ) * α)).card)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), Nat.zero_le _⟩
  obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  rw [hsup]
  exact (Finset.mem_filter.mp hr).2

private lemma bhRejectionsAux_card_eq {m : ℕ} {α : ℝ} (hα : 0 < α) {p : Fin m → ℝ}
    (_hR : 0 < bhRejectionsAux m α p) :
    (Finset.univ.filter (fun i : Fin m => p i ≤ (bhRejectionsAux m α p : ℝ) * α)).card =
      bhRejectionsAux m α p := by
  set R := bhRejectionsAux m α p
  have hge : R ≤ (Finset.univ.filter (fun i : Fin m => p i ≤ (R : ℝ) * α)).card :=
    bhRejectionsAux_mem
  have hle_m : R ≤ m := bhRejectionsAux_le m α p
  apply le_antisymm _ hge
  rcases eq_or_lt_of_le hle_m with hRm | hlt
  · change (Finset.univ.filter (fun i : Fin m => p i ≤ (R : ℝ) * α)).card ≤ R
    rw [hRm]
    exact (Finset.card_le_univ _).trans (by simp)
  · have hnot : R + 1 ∉ (Finset.range (m + 1)).filter
        (fun r : ℕ => r ≤ (Finset.univ.filter (fun i : Fin m => p i ≤ (r : ℝ) * α)).card) := by
      intro hmem
      have hle : R + 1 ≤ R := Finset.le_sup (f := id) hmem
      omega
    have hlt_card : (Finset.univ.filter (fun i : Fin m => p i ≤ ((R + 1 : ℕ) : ℝ) * α)).card < R + 1 := by
      by_contra hc
      push Not at hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)
    have hmono : (Finset.univ.filter (fun i : Fin m => p i ≤ (R : ℝ) * α)).card ≤
        (Finset.univ.filter (fun i : Fin m => p i ≤ ((R + 1 : ℕ) : ℝ) * α)).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have : (R : ℝ) * α ≤ ((R + 1 : ℕ) : ℝ) * α := by
        push_cast
        nlinarith
      exact hi.trans this
    omega

private lemma bhRejectionsAux_mono {m : ℕ} {α : ℝ} (_hα : 0 ≤ α) {p₁ p₂ : Fin m → ℝ}
    (hle : ∀ i, p₁ i ≤ p₂ i) :
    bhRejectionsAux m α p₂ ≤ bhRejectionsAux m α p₁ := by
  unfold bhRejectionsAux
  refine Finset.sup_le fun r hr => ?_
  have hr' := Finset.mem_filter.mp hr
  refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr'.1, hr'.2.trans ?_⟩)
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hle i).trans hi

private lemma measurable_bhRejectionsAux {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (α : ℝ) {p : Ω → Fin m → ℝ} (hp : ∀ i, Measurable (fun ω => p ω i)) :
    Measurable (fun ω => bhRejectionsAux m α (p ω)) := by
  have hfun : (fun ω => bhRejectionsAux m α (p ω)) =
      fun ω => (Finset.range (m + 1)).sup
        (fun r => if r ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card
          then r else 0) := by
    ext ω
    unfold bhRejectionsAux
    apply le_antisymm
    · refine Finset.sup_le fun r hr => ?_
      have hr' := Finset.mem_filter.mp hr
      exact Finset.le_sup_of_le hr'.1 (by simp [hr'.2])
    · refine Finset.sup_le fun r hr => ?_
      split_ifs with hcond
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr, hcond⟩)
      · exact Nat.zero_le _
  rw [hfun]
  have hcard : ∀ r : ℕ, Measurable (fun ω =>
      (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card) := by
    intro r
    have heq : (fun ω => (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card) =
        fun ω => ∑ i : Fin m, if p ω i ≤ (r : ℝ) * α then 1 else 0 := by
      ext ω
      rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite ((hp i) measurableSet_Iic) measurable_const measurable_const
  have hterm : ∀ r : ℕ, Measurable (fun ω =>
      if r ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card then r else 0) := by
    intro r
    exact Measurable.ite ((hcard r) measurableSet_Ici) measurable_const measurable_const
  have hgen : ∀ s : Finset ℕ, Measurable (fun ω =>
      s.sup (fun r =>
        if r ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card then r else 0)) := by
    intro s
    refine Finset.induction_on s measurable_const fun a s' _ ih => ?_
    have hsup : (fun ω => (insert a s').sup (fun r =>
          if r ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card then r else 0)) =
        fun ω => max
          (if a ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (a : ℝ) * α)).card then a else 0)
          (s'.sup (fun r =>
            if r ≤ (Finset.univ.filter (fun i : Fin m => p ω i ≤ (r : ℝ) * α)).card then r else 0)) := by
      ext ω
      simp [Finset.sup_insert]
    rw [hsup]
    exact (hterm a).max ih
  exact hgen (Finset.range (m + 1))

private lemma abel_simes_bound {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hmα : (m : ℝ) * α < 1)
    {F : ℕ → ℝ → ℝ} (hFm : ∀ r, Measurable (F r)) (hFmono : ∀ r, Monotone (F r))
    (hFbnd : ∀ r z, 0 ≤ F r z ∧ F r z ≤ 1) (hFtop : ∀ z, F m z = 1) :
    ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ)) *
      ∫ z in {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α}, (F r z - F (r - 1) z) ∂(gaussianReal 0 1) ≤ α := by
  set ν := gaussianReal 0 1
  set S : ℕ → Set ℝ := fun r => {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α}
  have hSm : ∀ r, MeasurableSet (S r) := fun r => stdNormalCDF_continuous.measurable measurableSet_Iic
  have hInt : ∀ r k, IntegrableOn (F k) (S r) ν := fun r k => by
    have hbd : ∀ z, ‖F k z‖ ≤ 1 := fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFbnd k z).1]
      exact (hFbnd k z).2
    exact (Integrable.of_bound (hFm k).aestronglyMeasurable 1 (ae_of_all _ hbd)).integrableOn
  have hsplit : ∀ r ∈ Finset.Icc 1 m,
      ∫ z in S r, (F r z - F (r - 1) z) ∂ν =
        (∫ z in S r, F r z ∂ν) - (∫ z in S r, F (r - 1) z ∂ν) := fun r _ =>
    integral_sub (hInt r r) (hInt r (r - 1))
  have hstep : ∀ r, 1 ≤ r → r < m →
      (1 / (r : ℝ)) * ∫ z in S r, F r z ∂ν ≤
        (1 / ((r + 1 : ℕ) : ℝ)) * ∫ z in S (r + 1), F r z ∂ν := by
    intro r hr1 hrm
    have hrα0 : 0 < (r : ℝ) * α := mul_pos (by exact_mod_cast hr1) hα
    have hrα1 : (r : ℝ) * α < 1 := by
      have : (r : ℝ) ≤ m := by exact_mod_cast hrm.le
      nlinarith
    have hr1α0 : 0 < ((r + 1 : ℕ) : ℝ) * α := mul_pos (by positivity) hα
    have hr1α1 : ((r + 1 : ℕ) : ℝ) * α < 1 := by
      have : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
      nlinarith
    obtain ⟨zr, hzr⟩ := stdNormalCDF_exists_eq hrα0 hrα1
    have hSr_eq : S r = Set.Iic zr := by
      ext z
      simp [S, ← hzr, stdNormalCDF_strictMono.le_iff_le]
    have hSub : S r ⊆ S (r + 1) := fun z hz => by
      have hle : (r : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α := by push_cast; nlinarith
      exact hz.trans hle
    have hdiff_set : S (r + 1) \ S r =
        {z : ℝ | (r : ℝ) * α < stdNormalCDF z ∧ stdNormalCDF z ≤ ((r + 1 : ℕ) : ℝ) * α} := by
      ext z; simp [S, and_comm, not_le]
    have hν_Sr : ν.real (S r) = (r : ℝ) * α := gaussianReal_prob_cdf_le hrα0 hrα1
    have hν_diff : ν.real (S (r + 1) \ S r) = α := by
      rw [hdiff_set, gaussianReal_prob_cdf_Ioc hrα0 (by push_cast; nlinarith) hr1α1]
      push_cast; ring
    have hI_le : ∫ z in S r, F r z ∂ν ≤ (r : ℝ) * α * F r zr := by
      have hconst : (r : ℝ) * α * F r zr = ∫ _ in S r, F r zr ∂ν := by
        rw [setIntegral_const, smul_eq_mul, hν_Sr]
      rw [hconst]
      refine setIntegral_mono_on (hInt r r) (integrable_const _).integrableOn (hSm r) fun z hz => ?_
      rw [hSr_eq] at hz
      exact hFmono r hz
    have hJ_ge : α * F r zr ≤ ∫ z in S (r + 1) \ S r, F r z ∂ν := by
      have hconst : α * F r zr = ∫ _ in S (r + 1) \ S r, F r zr ∂ν := by
        rw [setIntegral_const, smul_eq_mul, hν_diff]
      rw [hconst]
      refine setIntegral_mono_on (integrable_const _).integrableOn
        ((hInt (r + 1) r).mono_set Set.sdiff_subset) ((hSm (r + 1)).diff (hSm r)) fun z hz => ?_
      have hgt : stdNormalCDF zr < stdNormalCDF z := by
        rw [hzr]
        exact lt_of_not_ge fun hle => hz.2 hle
      exact hFmono r (stdNormalCDF_strictMono.lt_iff_lt.mp hgt).le
    have hunion : ∫ z in S (r + 1), F r z ∂ν =
        (∫ z in S r, F r z ∂ν) + ∫ z in S (r + 1) \ S r, F r z ∂ν := by
      have hu := setIntegral_union disjoint_sdiff_self_right ((hSm (r + 1)).diff (hSm r))
        (hInt r r) ((hInt (r + 1) r).mono_set Set.sdiff_subset)
      rwa [Set.union_sdiff_cancel hSub] at hu
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((r : ℝ) + 1) * ∫ z in S r, F r z ∂ν ≤
        (r : ℝ) * ∫ z in S (r + 1), F r z ∂ν := by
      nlinarith
    calc (1 / (r : ℝ)) * ∫ z in S r, F r z ∂ν
        = (((r : ℝ) + 1) * ∫ z in S r, F r z ∂ν) / ((r : ℝ) * ((r : ℝ) + 1)) := by
            field_simp
      _ ≤ ((r : ℝ) * ∫ z in S (r + 1), F r z ∂ν) / ((r : ℝ) * ((r : ℝ) + 1)) := by
            gcongr
      _ = (1 / ((r + 1 : ℕ) : ℝ)) * ∫ z in S (r + 1), F r z ∂ν := by
            push_cast
            field_simp
  have hsum_step : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∑ r ∈ Finset.Icc 1 k, (1 / (r : ℝ)) *
        ((∫ z in S r, F r z ∂ν) - (∫ z in S r, F (r - 1) z ∂ν)) ≤
        (1 / (k : ℝ)) * ∫ z in S k, F k z ∂ν := by
    intro k hk1 hkm
    induction k, hk1 using Nat.le_induction with
    | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_div, inv_one, one_mul,
          Nat.sub_self]
        have h0nonneg : 0 ≤ ∫ z in S 1, F 0 z ∂ν :=
          setIntegral_nonneg (hSm 1) fun z _ => (hFbnd 0 z).1
        linarith
    | succ k hk1 ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have ih' := ih (Nat.le_of_succ_le hkm)
        have hs := hstep k hk1 (Nat.lt_of_succ_le hkm)
        have hsub_eq : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub_eq]
        linarith
  calc ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ)) *
          ∫ z in S r, (F r z - F (r - 1) z) ∂ν
      = ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ)) *
          ((∫ z in S r, F r z ∂ν) - (∫ z in S r, F (r - 1) z ∂ν)) :=
        Finset.sum_congr rfl fun r hr => by rw [hsplit r hr]
    _ ≤ (1 / (m : ℝ)) * ∫ z in S m, F m z ∂ν := hsum_step m hm le_rfl
    _ = (1 / (m : ℝ)) * ∫ _ in S m, (1 : ℝ) ∂ν := by
        rw [setIntegral_congr_fun (hSm m) fun z _ => hFtop z]
    _ = (1 / (m : ℝ)) * ν.real (S m) := by simp [smul_eq_mul]
    _ = (1 / (m : ℝ)) * ((m : ℝ) * α) := by
        congr 1; exact gaussianReal_prob_cdf_le (mul_pos (by exact_mod_cast hm) hα) hmα
    _ = α := by
        have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        field_simp

private lemma simes_pos_corr_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hmα : (m : ℝ) * α < 1)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsCorrMatrix S) (hSnonneg : ∀ i j, 0 ≤ S i j) :
    (multivariateGaussian 0 S).real
      {x : EuclideanSpace ℝ (Fin m) | 0 < bhRejectionsAux m α (fun i => stdNormalCDF (x i))} ≤
        (m : ℝ) * α := by
  set μ := multivariateGaussian 0 S
  have : IsGaussian μ := isGaussian_multivariateGaussian
  have : IsProbabilityMeasure μ := inferInstance
  let R : EuclideanSpace ℝ (Fin m) → ℕ :=
    fun x => bhRejectionsAux m α (fun i => stdNormalCDF (x i))
  have hR_meas : Measurable R :=
    measurable_bhRejectionsAux α fun i =>
      stdNormalCDF_continuous.measurable.comp (EuclideanSpace.proj i).continuous.measurable
  have hset_pos : {x : EuclideanSpace ℝ (Fin m) | 0 < R x} =
      ⋃ r ∈ Finset.Icc 1 m, {x | R x = r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨R x, ⟨h, bhRejectionsAux_le m α _⟩, rfl⟩
    · rintro ⟨r, ⟨hr1, _⟩, hr⟩
      omega
  have hdisj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint (fun r => {x : EuclideanSpace ℝ (Fin m) | R x = r}) := by
    intro r₁ _ r₂ _ hne
    exact Set.disjoint_left.mpr fun x h1 h2 => hne (h1.symm.trans h2)
  have hmeas_sum : μ.real {x | 0 < R x} = ∑ r ∈ Finset.Icc 1 m, μ.real {x | R x = r} := by
    rw [hset_pos, measureReal_biUnion_finset hdisj (fun r _ => hR_meas (measurableSet_singleton r))]
  have hterm_eq : ∀ r ∈ Finset.Icc 1 m,
      (r : ℝ) * μ.real {x | R x = r} =
        ∑ i : Fin m, μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} := by
    intro r hr
    have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
    have hset_eq : ∀ x, R x = r →
        (∑ i : Fin m, ({x : EuclideanSpace ℝ (Fin m) | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α}).indicator
          (fun _ => (1 : ℝ)) x) = (r : ℝ) := by
      intro x hx
      have hx' : bhRejectionsAux m α (fun i => stdNormalCDF (x i)) = r := hx
      have hcard : (Finset.univ.filter (fun i : Fin m => stdNormalCDF (x i) ≤ (R x : ℝ) * α)).card =
          R x := bhRejectionsAux_card_eq hα (by rw [hx']; exact hrpos)
      rw [hx] at hcard
      have hsum : (∑ i : Fin m, ({x : EuclideanSpace ℝ (Fin m) |
            R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α}).indicator (fun _ => (1 : ℝ)) x) =
          ((Finset.univ.filter (fun i : Fin m => stdNormalCDF (x i) ≤ (r : ℝ) * α)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hle : stdNormalCDF (x i) ≤ (r : ℝ) * α
        · simp [Set.indicator_of_mem, hx, hle]
        · simp [Set.indicator_of_notMem, hle]
      rw [hsum, hcard]
    have hint_lhs :
        (∫ x, ∑ i : Fin m, ({x : EuclideanSpace ℝ (Fin m) |
            R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α}).indicator (fun _ => (1 : ℝ)) x ∂μ) =
          (∫ x, ({x : EuclideanSpace ℝ (Fin m) | R x = r}).indicator (fun _ => (r : ℝ)) x ∂μ) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : R x = r
      · rw [Set.indicator_of_mem (show x ∈ {x | R x = r} from hx), hset_eq x hx]
      · rw [Set.indicator_of_notMem (show x ∉ {x | R x = r} from hx)]
        refine Finset.sum_eq_zero fun i _ => ?_
        exact Set.indicator_of_notMem (fun h => hx h.1) _
    have hm_set : ∀ i : Fin m,
        MeasurableSet {x : EuclideanSpace ℝ (Fin m) | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} := by
      intro i
      refine (hR_meas (measurableSet_singleton r)).inter ?_
      exact (stdNormalCDF_continuous.measurable.comp (EuclideanSpace.proj i).continuous.measurable)
        measurableSet_Iic
    have hm_r : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | R x = r} :=
      hR_meas (measurableSet_singleton r)
    rw [integral_finsetSum _ fun i _ =>
        (integrable_const (1 : ℝ)).indicator (hm_set i)] at hint_lhs
    simp_rw [integral_indicator_const (1 : ℝ) (hm_set _), smul_eq_mul, mul_one] at hint_lhs
    rw [integral_indicator_const (r : ℝ) hm_r, smul_eq_mul] at hint_lhs
    linarith [hint_lhs]
  have hswap : μ.real {x | 0 < R x} =
      ∑ i : Fin m, ∑ r ∈ Finset.Icc 1 m,
        (1 / (r : ℝ)) * μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} := by
    rw [hmeas_sum]
    calc ∑ r ∈ Finset.Icc 1 m, μ.real {x | R x = r}
        = ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ)) * ((r : ℝ) * μ.real {x | R x = r}) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr0 : (r : ℝ) ≠ 0 := by
              exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
            field_simp
      _ = ∑ r ∈ Finset.Icc 1 m, ∑ i : Fin m,
            (1 / (r : ℝ)) * μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hterm_eq r hr, Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ r ∈ Finset.Icc 1 m,
            (1 / (r : ℝ)) * μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} :=
            Finset.sum_comm
  rw [hswap]
  calc ∑ i : Fin m, ∑ r ∈ Finset.Icc 1 m,
          (1 / (r : ℝ)) * μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α}
      ≤ ∑ _i : Fin m, α := by
        refine Finset.sum_le_sum fun i _ => ?_
        let L_Y : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toContinuousLinearMap.comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) -
            (ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (fun j => S i j))
        let Y : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) := fun x j => x j - S i j * x i
        have hY_eq : Y = L_Y := by
          ext x j
          simp [Y, L_Y, smul_eq_mul, mul_comm]
        let L_joint : EuclideanSpace ℝ (Fin m) →L[ℝ] ((Unit → ℝ) × (Fin m → ℝ)) :=
          ContinuousLinearMap.prod
            (ContinuousLinearMap.pi fun _ : Unit => EuclideanSpace.proj i) L_Y
        have hlaw_id : HasGaussianLaw id μ := ⟨by simpa using inferInstanceAs (IsGaussian μ)⟩
        have hjoint_gauss : HasGaussianLaw (fun x => (fun _ : Unit => x i, Y x)) μ := by
          have hcomp : (fun x => (fun _ : Unit => x i, Y x)) = ⇑L_joint ∘ id := by
            ext x
            · simp [L_joint]
            · rw [hY_eq]; rfl
          rw [hcomp]
          exact hlaw_id.map L_joint
        have hcov0 : ∀ (_ : Unit) (j : Fin m), cov[fun x => x i, fun x => Y x j; μ] = 0 := by
          intro _ j
          have hmem : ∀ k : Fin m, MemLp (fun x : EuclideanSpace ℝ (Fin m) => x k) 2 μ :=
            fun k => (hlaw_id.map (EuclideanSpace.proj k)).memLp_two
          have hY_sub : (fun x : EuclideanSpace ℝ (Fin m) => Y x j) =
              fun x => x j - S i j * x i := rfl
          rw [hY_sub, covariance_fun_sub_right (hmem i) (hmem j) ((hmem i).const_mul (S i j)),
            covariance_const_mul_right, covariance_eval_multivariateGaussian hS.1 i j,
            covariance_eval_multivariateGaussian hS.1 i i, hS.2 i]
          ring
        have hind_u : IndepFun (fun x (_ : Unit) => x i) Y μ :=
          hjoint_gauss.indepFun_of_covariance_eval hcov0
        have hind : IndepFun (fun x => x i) Y μ :=
          hind_u.comp (measurable_pi_apply ()) measurable_id
        have hm_xi : Measurable (fun x : EuclideanSpace ℝ (Fin m) => x i) :=
          (EuclideanSpace.proj i).continuous.measurable
        have hm_Y : Measurable Y := by
          rw [hY_eq]
          exact L_Y.continuous.measurable
        have hprod : μ.map (fun x => (x i, Y x)) = (gaussianReal 0 1).prod (μ.map Y) := by
          have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS.1 (i := i)
          simp only [PiLp.zero_apply, hS.2 i, Real.toNNReal_one] at hmp
          rw [indepFun_iff_map_prod_eq_prod_map_map hm_xi.aemeasurable hm_Y.aemeasurable] at hind
          rw [hind, hmp.map_eq]
        let ν₁ := gaussianReal 0 1
        let ν₂ := μ.map Y
        have : IsProbabilityMeasure ν₂ := Measure.isProbabilityMeasure_map hm_Y.aemeasurable
        let F : ℕ → ℝ → ℝ := fun r z =>
          ν₂.real {y : Fin m → ℝ | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r}
        have hFm : ∀ r, Measurable (F r) := by
          intro r
          have hm_set : MeasurableSet
              {p : ℝ × (Fin m → ℝ) |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j)) ≤ r} := by
            have hm_R : Measurable (fun p : ℝ × (Fin m → ℝ) =>
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j))) := by
              refine measurable_bhRejectionsAux α fun j => ?_
              refine stdNormalCDF_continuous.measurable.comp ?_
              exact (measurable_const.mul measurable_fst).add
                ((measurable_pi_apply j).comp measurable_snd)
            exact hm_R measurableSet_Iic
          exact (measurable_measure_prodMk_left hm_set).ennreal_toReal
        have hFmono : ∀ r, Monotone (F r) := by
          intro r z₁ z₂ hz
          refine measureReal_mono fun y hy => ?_
          have hle_p : ∀ j : Fin m, stdNormalCDF (S i j * z₁ + y j) ≤ stdNormalCDF (S i j * z₂ + y j) := by
            intro j
            exact stdNormalCDF_mono (by gcongr; exact hSnonneg i j)
          exact (bhRejectionsAux_mono hα.le hle_p).trans hy
        have hFbnd : ∀ r z, 0 ≤ F r z ∧ F r z ≤ 1 := fun r z =>
          ⟨MeasureTheory.measureReal_nonneg, measureReal_le_one⟩
        have hFtop : ∀ z, F m z = 1 := fun z => by
          have hall : {y : Fin m → ℝ | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ m} =
              Set.univ := by
            ext y
            simp [bhRejectionsAux_le]
          simp [F, hall, Measure.real_def]
        have hrewrite : ∀ r ∈ Finset.Icc 1 m,
            μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} =
              ∫ z in {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α}, (F r z - F (r - 1) z) ∂ν₁ := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          let A : Set (ℝ × (Fin m → ℝ)) :=
            {p | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j)) = r ∧
              stdNormalCDF p.1 ≤ (r : ℝ) * α}
          have hA_meas : MeasurableSet A := by
            have hm_R : Measurable (fun p : ℝ × (Fin m → ℝ) =>
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j))) := by
              refine measurable_bhRejectionsAux α fun j => stdNormalCDF_continuous.measurable.comp ?_
              exact (measurable_const.mul measurable_fst).add
                ((measurable_pi_apply j).comp measurable_snd)
            exact (hm_R (measurableSet_singleton r)).inter
              ((stdNormalCDF_continuous.measurable.comp measurable_fst) measurableSet_Iic)
          have hpre : {x : EuclideanSpace ℝ (Fin m) | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α} =
              (fun x => (x i, Y x)) ⁻¹' A := by
            ext x
            have hrec : ∀ j, S i j * x i + Y x j = x j := fun j => by simp [Y]
            simp [A, R, hrec]
          rw [hpre, Measure.real_def, ← Measure.map_apply (hm_xi.prodMk hm_Y) hA_meas, hprod,
            Measure.prod_apply hA_meas]
          have hfiber : ∀ z, ν₂ (Prod.mk z ⁻¹' A) =
              if stdNormalCDF z ≤ (r : ℝ) * α then
                ν₂ {y | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r}
              else 0 := by
            intro z
            by_cases hz : stdNormalCDF z ≤ (r : ℝ) * α
            · rw [if_pos hz]
              congr 1
              ext y
              simp [A, hz]
            · rw [if_neg hz]
              have hemp : Prod.mk z ⁻¹' A = ∅ := by
                ext y
                simp [A, hz]
              rw [hemp, measure_empty]
          have h_linteg :
              (∫⁻ z, ν₂ (Prod.mk z ⁻¹' A) ∂ν₁) =
                ∫⁻ z in {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α},
                  ν₂ {y | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r} ∂ν₁ := by
            have hm_S : MeasurableSet {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α} :=
              stdNormalCDF_continuous.measurable measurableSet_Iic
            rw [← lintegral_indicator hm_S]
            refine lintegral_congr fun z => ?_
            rw [hfiber z]
            by_cases hz : stdNormalCDF z ≤ (r : ℝ) * α
            · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α} from hz), if_pos hz]
            · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α} from hz), if_neg hz]
          rw [h_linteg]
          have hne_top : ∀ᵐ z ∂(ν₁.restrict {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α}),
              ν₂ {y | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r} < ∞ :=
            ae_of_all _ fun z => measure_lt_top _ _
          have hmeas_fib : Measurable (fun z =>
              ν₂ {y | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r}) := by
            have hA0 : MeasurableSet {p : ℝ × (Fin m → ℝ) |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j)) = r} := by
              have hm_R : Measurable (fun p : ℝ × (Fin m → ℝ) =>
                  bhRejectionsAux m α (fun j => stdNormalCDF (S i j * p.1 + p.2 j))) := by
                refine measurable_bhRejectionsAux α fun j =>
                  stdNormalCDF_continuous.measurable.comp ?_
                exact (measurable_const.mul measurable_fst).add
                  ((measurable_pi_apply j).comp measurable_snd)
              exact hm_R (measurableSet_singleton r)
            exact measurable_measure_prodMk_left hA0
          rw [← integral_toReal hmeas_fib.aemeasurable hne_top]
          refine setIntegral_congr_fun (stdNormalCDF_continuous.measurable measurableSet_Iic) fun z _ => ?_
          have hm_r1 : MeasurableSet {y : Fin m → ℝ |
              bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r - 1} :=
            (measurable_bhRejectionsAux α fun j =>
              stdNormalCDF_continuous.measurable.comp
                (measurable_const.add (measurable_pi_apply j))) measurableSet_Iic
          have hsub : {y : Fin m → ℝ |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r - 1} ⊆
              {y : Fin m → ℝ |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r} :=
            fun y hy => hy.trans (Nat.sub_le r 1)
          have hdiff : {y : Fin m → ℝ |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r} =
              {y : Fin m → ℝ |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r} \
              {y : Fin m → ℝ |
                bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) ≤ r - 1} := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
            omega
          change ν₂.real {y | bhRejectionsAux m α (fun j => stdNormalCDF (S i j * z + y j)) = r} =
            F r z - F (r - 1) z
          rw [hdiff, measureReal_sdiff hsub hm_r1]
        have hsum_rw :
            (∑ r ∈ Finset.Icc 1 m,
              (1 / (r : ℝ)) * μ.real {x | R x = r ∧ stdNormalCDF (x i) ≤ (r : ℝ) * α}) =
            ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ)) *
              ∫ z in {z : ℝ | stdNormalCDF z ≤ (r : ℝ) * α}, (F r z - F (r - 1) z) ∂ν₁ :=
          Finset.sum_congr rfl fun r hr => by rw [hrewrite r hr]
        rw [hsum_rw]
        exact abel_simes_bound hm hα hmα hFm hFmono hFbnd hFtop
    _ = (m : ℝ) * α := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma simes_component_le {K : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : IsCorrMatrix S)
    (g : Finset (Fin K)) (hg : g.Nonempty) (hg_nonneg : ∀ i ∈ g, ∀ j ∈ g, 0 ≤ S i j) :
    (multivariateGaussian 0 S).real
      {x : EuclideanSpace ℝ (Fin K) |
        ∃ r ∈ Finset.Icc 1 g.card, r ≤ (g.filter (fun i => stdNormalCDF (x i) ≤ (r : ℝ) * q / K)).card} ≤
      (g.card : ℝ) * q / K := by
  set m := g.card
  have hm : 1 ≤ m := hg.card_pos
  have hK : 1 ≤ K := le_trans hm (by simpa using Finset.card_le_univ g)
  have hα : 0 < q / K := div_pos hq (by exact_mod_cast hK)
  have hmα : (m : ℝ) * (q / K) < 1 := by
    have hle : (m : ℝ) ≤ K := by exact_mod_cast (by simpa using Finset.card_le_univ g : m ≤ K)
    calc (m : ℝ) * (q / K) ≤ (K : ℝ) * (q / K) := by gcongr
      _ = q := mul_div_cancel₀ q (by exact_mod_cast (by omega : K ≠ 0))
      _ < 1 := hq1
  let e : Fin m ≃o g := g.orderIsoOfFin rfl
  let Sg : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun a b => S (e a).1 (e b).1)
  have hSg_psd : Sg.PosSemidef := hS.1.submatrix (fun a => (e a).1)
  have hSg : IsCorrMatrix Sg := ⟨hSg_psd, fun a => hS.2 (e a).1⟩
  have hSg_nonneg : ∀ a b, 0 ≤ Sg a b := fun a b => hg_nonneg (e a).1 (e a).2 (e b).1 (e b).2
  let projL : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin m => EuclideanSpace.proj (e a).1)
  have hmap : (multivariateGaussian 0 S).map projL = multivariateGaussian 0 Sg := by
    have hgauss_S : IsGaussian (multivariateGaussian 0 S) := isGaussian_multivariateGaussian
    have hlaw_S : HasGaussianLaw id (multivariateGaussian 0 S) := ⟨by simpa using hgauss_S⟩
    have : IsGaussian ((multivariateGaussian 0 S).map projL) := (hlaw_S.map projL).isGaussian_map
    have : IsGaussian (multivariateGaussian 0 Sg) := isGaussian_multivariateGaussian
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis fun a b => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hSg_psd,
        covariance_map]
      · have h_ev : ∀ a' : Fin m,
            (fun u : EuclideanSpace ℝ (Fin m) =>
              ⟪(EuclideanSpace.basisFun (Fin m) ℝ).toBasis a', u⟫) ∘ projL =
              fun x : EuclideanSpace ℝ (Fin K) => x (e a').1 := by
          intro a'
          ext x
          simp [projL, PiLp.inner_apply]
        rw [h_ev a, h_ev b, covariance_eval_multivariateGaussian hS.1]
        simp [Sg]
      · exact (continuous_const.inner continuous_id).aestronglyMeasurable
      · exact (continuous_const.inner continuous_id).aestronglyMeasurable
      · exact projL.continuous.aemeasurable
      · exact IsGaussian.memLp_two_id
  let E_K := {x : EuclideanSpace ℝ (Fin K) |
    ∃ r ∈ Finset.Icc 1 m, r ≤ (g.filter (fun i => stdNormalCDF (x i) ≤ (r : ℝ) * q / K)).card}
  let E_m := {y : EuclideanSpace ℝ (Fin m) | 0 < bhRejectionsAux m (q / K) (fun a => stdNormalCDF (y a))}
  have hpre : E_K = projL ⁻¹' E_m := by
    ext x
    have hcard_eq : ∀ r : ℕ,
        (g.filter (fun i => stdNormalCDF (x i) ≤ (r : ℝ) * q / K)).card =
          (Finset.univ.filter (fun a : Fin m => stdNormalCDF ((projL x) a) ≤ (r : ℝ) * (q / K))).card := by
      intro r
      refine Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun a ha => ?_)
      · have hi' := Finset.mem_filter.mp hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, projL]
        simpa [mul_div_assoc] using hi'.2
      · have := congrArg (fun a => (e a).1) h
        simpa using this
      · have ha' := Finset.mem_filter.mp ha
        refine ⟨(e a).1, Finset.mem_filter.mpr ⟨(e a).2, ?_⟩, ?_⟩
        · simp only [projL] at ha'
          simpa [mul_div_assoc] using ha'.2
        · simp
    simp only [E_K, E_m, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, hcard⟩
      rw [hcard_eq r] at hcard
      have hr_le : r ≤ m := (Finset.mem_Icc.mp hr).2
      have hr_mem : r ∈ (Finset.range (m + 1)).filter
          (fun r : ℕ => r ≤ (Finset.univ.filter
            (fun a : Fin m => stdNormalCDF ((projL x) a) ≤ (r : ℝ) * (q / K))).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcard⟩
      exact lt_of_lt_of_le (Finset.mem_Icc.mp hr).1 (Finset.le_sup (f := id) hr_mem)
    · intro hpos
      refine ⟨bhRejectionsAux m (q / K) (fun a => stdNormalCDF ((projL x) a)),
        Finset.mem_Icc.mpr ⟨hpos, bhRejectionsAux_le m (q / K) _⟩, ?_⟩
      rw [hcard_eq]
      exact bhRejectionsAux_mem
  have hm_Em : MeasurableSet E_m :=
    (measurable_bhRejectionsAux (q / K) fun a =>
      stdNormalCDF_continuous.measurable.comp (EuclideanSpace.proj a).continuous.measurable)
      measurableSet_Ioi
  change (multivariateGaussian 0 S).real E_K ≤ (g.card : ℝ) * q / K
  rw [hpre, Measure.real_def, ← Measure.map_apply projL.continuous.measurable hm_Em, hmap]
  calc (multivariateGaussian 0 Sg).real E_m ≤ (m : ℝ) * (q / K) :=
        simes_pos_corr_le hm hα hmα hSg hSg_nonneg
    _ = (g.card : ℝ) * q / K := by ring

section DimensionEightBound

open scoped MatrixOrder Classical

private lemma high_corr_reach_nonneg {S : Matrix (Fin 8) (Fin 8) ℝ} (hS : IsCorrMatrix S) :
    let E : Fin 8 → Fin 8 → Prop := fun a b => (48 : ℝ) / 49 < S a b
    ∀ i j : Fin 8,
      (∃ n : ℕ, ∃ f : ℕ → Fin 8, f 0 = i ∧ f n = j ∧ ∀ k < n, E (f k) (f (k + 1))) →
      0 ≤ S i j := by
  intro E i j hreach
  by_cases hij : i = j
  · subst hij
    rw [hS.2 i]
    norm_num
  have hS0 : (0 : Matrix (Fin 8) (Fin 8) ℝ) ≤ S := hS.1.nonneg
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt S) := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsqrt_mul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  let v : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun a => WithLp.toLp 2 (fun c => CFC.sqrt S a c)
  have hinner : ∀ a b : Fin 8, inner ℝ (v a) (v b) = S a b := by
    intro a b
    have hconj : ∀ c : Fin 8, CFC.sqrt S b c = CFC.sqrt S c b := by
      intro c
      have h := congrFun (congrFun hsqrt_sa c) b
      simpa [Matrix.star_apply] using h
    calc inner ℝ (v a) (v b)
        = ∑ c : Fin 8, CFC.sqrt S a c * CFC.sqrt S b c := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
      _ = ∑ c : Fin 8, CFC.sqrt S a c * CFC.sqrt S c b := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hconj c]
      _ = (CFC.sqrt S * CFC.sqrt S) a b := by
            simp [Matrix.mul_apply]
      _ = S a b := by rw [hsqrt_mul]
  have hnorm_sq : ∀ a : Fin 8, ‖v a‖ ^ 2 = 1 := by
    intro a
    rw [← real_inner_self_eq_norm_sq, hinner a a, hS.2 a]
  have hdiff_sq : ∀ a b : Fin 8, ‖v a - v b‖ ^ 2 = 2 - 2 * S a b := by
    intro a b
    rw [norm_sub_sq_real, hnorm_sq a, hnorm_sq b, hinner a b]
    ring
  have hedge_lt : ∀ a b : Fin 8, E a b → ‖v a - v b‖ < Real.sqrt 2 / 7 := by
    intro a b hab
    have hsq : ‖v a - v b‖ ^ 2 < (Real.sqrt 2 / 7) ^ 2 := by
      rw [hdiff_sq a b, div_pow, Real.sq_sqrt (by norm_num)]
      have hE : (48 : ℝ) / 49 < S a b := hab
      linarith
    have hpos : 0 < Real.sqrt 2 / 7 := by positivity
    by_contra hge
    push Not at hge
    have : (Real.sqrt 2 / 7) ^ 2 ≤ ‖v a - v b‖ ^ 2 := by
      nlinarith
    linarith
  have hshort : ∀ n : ℕ, ∀ f : ℕ → Fin 8, f 0 = i → f n = j →
      (∀ k < n, E (f k) (f (k + 1))) →
      ∃ m ≤ 7, ∃ g : ℕ → Fin 8, g 0 = i ∧ g m = j ∧ ∀ k < m, E (g k) (g (k + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf0 hfn hstep
      by_cases hle7 : n ≤ 7
      · exact ⟨n, hle7, f, hf0, hfn, hstep⟩
      · have hgt7 : 7 < n := Nat.lt_of_not_ge hle7
        have hcard : Fintype.card (Fin 8) < (Finset.range (n + 1)).card := by
          simp only [Fintype.card_fin, Finset.card_range]
          omega
        obtain ⟨a, ha, b, hb, hab_ne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to
            (f := f) hcard (fun k _ => Finset.mem_univ (f k))
        rw [Finset.mem_range] at ha hb
        wlog hab : a < b generalizing a b
        · exact this b hb a ha hab_ne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
        let n' := n - (b - a)
        let g : ℕ → Fin 8 := fun k => if k ≤ a then f k else f (k + (b - a))
        have hn'_lt : n' < n := by dsimp [n']; omega
        have hg0 : g 0 = i := by
          simp [g, hf0]
        have hgn' : g n' = j := by
          by_cases hna : n' ≤ a
          · dsimp only [n'] at hna
            have hba : b = n := by omega
            have hna_eq : n' = a := by dsimp [n']; omega
            simp [g, hna_eq, heq, hba, hfn]
          · have hadd : n' + (b - a) = n := by dsimp [n']; omega
            simp [g, hna, hadd, hfn]
        have hgstep : ∀ k < n', E (g k) (g (k + 1)) := by
          intro k hk
          by_cases hk_lt : k < a
          · have hk1 : k + 1 ≤ a := by omega
            simp only [g, hk_lt.le, ↓reduceIte, hk1]
            exact hstep k (by omega)
          · by_cases hk_eq : k = a
            · subst hk_eq
              have hk1 : ¬ k + 1 ≤ k := by omega
              have hadd : k + 1 + (b - k) = b + 1 := by omega
              simp only [g, le_refl, ↓reduceIte, hk1, hadd, heq]
              exact hstep b (by omega)
            · have hk_gt : ¬ k ≤ a := by omega
              have hk1_gt : ¬ k + 1 ≤ a := by omega
              have hadd : k + 1 + (b - a) = k + (b - a) + 1 := by omega
              simp only [g, hk_gt, ↓reduceIte, hk1_gt, hadd]
              exact hstep (k + (b - a)) (by omega)
        exact ih n' hn'_lt g hg0 hgn' hgstep
  obtain ⟨n, f, hf0, hfn, hstep⟩ := hreach
  obtain ⟨m, hm7, g, hg0, hgm, hgstep⟩ := hshort n f hf0 hfn hstep
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    exact hij (hg0.symm.trans hgm)
  have hwalk : ∀ t : ℕ, 1 ≤ t → t ≤ m → ‖v (g 0) - v (g t)‖ < (t : ℝ) * (Real.sqrt 2 / 7) := by
    intro t ht1 htm
    induction t with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hedge_lt (g 0) (g 1) (hgstep 0 (by omega))
      · have hk1 : 1 ≤ k := by omega
        have ih_prev := ihk hk1 (by omega)
        have hstep_k := hedge_lt (g k) (g (k + 1)) (hgstep k (by omega))
        have htri : ‖v (g 0) - v (g (k + 1))‖ ≤ ‖v (g 0) - v (g k)‖ + ‖v (g k) - v (g (k + 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub (v (g 0)) (v (g k)) (v (g (k + 1)))
        have hcast : ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2 / 7) =
            (k : ℝ) * (Real.sqrt 2 / 7) + Real.sqrt 2 / 7 := by
          push_cast; ring
        linarith
  have hdist_lt : ‖v i - v j‖ < Real.sqrt 2 := by
    have h1 := hwalk m hm_pos le_rfl
    rw [hg0, hgm] at h1
    have h2 : (m : ℝ) * (Real.sqrt 2 / 7) ≤ 7 * (Real.sqrt 2 / 7) := by
      have hm_le : (m : ℝ) ≤ 7 := by exact_mod_cast hm7
      have hnonneg : 0 ≤ Real.sqrt 2 / 7 := by positivity
      exact mul_le_mul_of_nonneg_right hm_le hnonneg
    have h3 : 7 * (Real.sqrt 2 / 7) = Real.sqrt 2 := by ring
    linarith
  have hdist_sq : ‖v i - v j‖ ^ 2 < 2 := by
    have hnonneg : 0 ≤ ‖v i - v j‖ := norm_nonneg _
    have : ‖v i - v j‖ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by norm_num)] at this
  rw [hdiff_sq i j] at hdist_sq
  linarith

private lemma two_coord_tail_le {S : Matrix (Fin 8) (Fin 8) ℝ} (hS : IsCorrMatrix S)
    {i j : Fin 8} (hij_corr : S i j ≤ (48 : ℝ) / 49) {t : ℝ} (ht : 1 ≤ t) :
    (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin 8) | x i + x j ≤ -2 * t} ≤
      2 * Real.exp (-(((98 : ℝ) / 97 - 1) * t ^ 2 / 2)) * stdNormalTail t := by
  let μ := (multivariateGaussian 0 S : Measure (EuclideanSpace ℝ (Fin 8)))
  have : IsGaussian μ := inferInstance
  have : IsProbabilityMeasure μ := inferInstance
  let L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := EuclideanSpace.proj i + EuclideanSpace.proj j
  have hlaw_id : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hlaw_L : HasGaussianLaw L μ := hlaw_id.map L
  have hmap : μ.map L = gaussianReal (μ[L]) (Var[L; μ]).toNNReal := hlaw_L.map_eq_gaussianReal
  have hmem : ∀ k : Fin 8, MemLp (fun x : EuclideanSpace ℝ (Fin 8) => x k) 2 μ :=
    fun k => (hlaw_id.map (EuclideanSpace.proj k)).memLp_two
  have hint_k : ∀ k : Fin 8, ∫ x : EuclideanSpace ℝ (Fin 8), x k ∂μ = 0 := by
    intro k
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS.1 (i := k)
    have h1 : (∫ x : EuclideanSpace ℝ (Fin 8), x k ∂μ) =
        ∫ z : ℝ, z ∂(μ.map (fun x : EuclideanSpace ℝ (Fin 8) => x k)) :=
      (integral_map ((EuclideanSpace.proj k).continuous.measurable.aemeasurable)
        measurable_id.aestronglyMeasurable).symm
    rw [h1, hmp.map_eq, integral_id_gaussianReal]
    rfl
  have hmean : μ[L] = 0 := by
    have hL_eq : (L : EuclideanSpace ℝ (Fin 8) → ℝ) = fun x => x i + x j := rfl
    rw [hL_eq, integral_add ((hmem i).integrable one_le_two) ((hmem j).integrable one_le_two),
      hint_k i, hint_k j, add_zero]
  have hvar : Var[L; μ] = 2 + 2 * S i j := by
    have hL_eq : (L : EuclideanSpace ℝ (Fin 8) → ℝ) = fun x => x i + x j := rfl
    have hint_ij : ∀ a b : Fin 8, ∫ x : EuclideanSpace ℝ (Fin 8), x a * x b ∂μ = S a b := by
      intro a b
      have hcov := covariance_eval_multivariateGaussian (μ := 0) hS.1 a b
      rw [covariance_eq_sub (hmem a) (hmem b), hint_k a, hint_k b, mul_zero, sub_zero] at hcov
      exact hcov
    rw [hL_eq, variance_eq_integral (by fun_prop)]
    have hmean_raw : ∫ x : EuclideanSpace ℝ (Fin 8), (x i + x j) ∂μ = 0 := by
      simpa [hL_eq] using hmean
    rw [hmean_raw]
    simp only [sub_zero]
    have hsq_eq : (fun x : EuclideanSpace ℝ (Fin 8) => (x i + x j) ^ 2) =
        fun x => x i * x i + 2 * (x i * x j) + x j * x j := by
      ext x; ring
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 8) => x i * x i) μ :=
      (hmem i).integrable_mul (hmem i)
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 8) => 2 * (x i * x j)) μ :=
      ((hmem i).integrable_mul (hmem j)).const_mul 2
    have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin 8) => x j * x j) μ :=
      (hmem j).integrable_mul (hmem j)
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 8) => x i * x i + 2 * (x i * x j)) μ :=
      h1.add h2
    rw [hsq_eq]
    calc ∫ x : EuclideanSpace ℝ (Fin 8), (x i * x i + 2 * (x i * x j) + x j * x j) ∂μ
        = (∫ x : EuclideanSpace ℝ (Fin 8), (x i * x i + 2 * (x i * x j)) ∂μ) +
            ∫ x : EuclideanSpace ℝ (Fin 8), x j * x j ∂μ := integral_add h12 h3
      _ = ((∫ x : EuclideanSpace ℝ (Fin 8), x i * x i ∂μ) +
            ∫ x : EuclideanSpace ℝ (Fin 8), 2 * (x i * x j) ∂μ) +
            ∫ x : EuclideanSpace ℝ (Fin 8), x j * x j ∂μ := by
          rw [integral_add h1 h2]
      _ = 2 + 2 * S i j := by
          rw [integral_const_mul, hint_ij i i, hint_ij i j, hint_ij j j, hS.2 i, hS.2 j]
          ring
  have hprob_map : μ.real {x : EuclideanSpace ℝ (Fin 8) | x i + x j ≤ -2 * t} =
      (gaussianReal 0 (Var[L; μ]).toNNReal).real (Set.Iic (-2 * t)) := by
    have hpre : {x : EuclideanSpace ℝ (Fin 8) | x i + x j ≤ -2 * t} = L ⁻¹' Set.Iic (-2 * t) := by
      ext x
      simp [L]
    rw [hpre, Measure.real_def, ← Measure.map_apply L.continuous.measurable measurableSet_Iic,
      hmap, hmean]
    rfl
  rw [hprob_map]
  by_cases hv : 2 + 2 * S i j ≤ 0
  · have hv0 : (Var[L; μ]).toNNReal = 0 := by
      rw [hvar]
      exact Real.toNNReal_of_nonpos hv
    rw [hv0, gaussianReal_zero_var]
    have hdirac : (Measure.dirac (0 : ℝ)).real (Set.Iic (-2 * t)) = 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
      · simp
      · simp only [Set.mem_Iic, not_le]
        linarith
    rw [hdirac]
    have htail_nn : 0 ≤ stdNormalTail t := MeasureTheory.measureReal_nonneg
    positivity
  · have hv_pos : 0 < 2 + 2 * S i j := lt_of_not_ge hv
    have hv_le : 2 + 2 * S i j ≤ 194 / 49 := by linarith
    let v := 2 + 2 * S i j
    let σ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
    have hmap_scale : (gaussianReal 0 1).map (fun z => σ * z) =
        gaussianReal 0 (Var[L; μ]).toNNReal := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp [hvar, hσ_sq, hv_pos.le, v]
    have htail_eq : (gaussianReal 0 (Var[L; μ]).toNNReal).real (Set.Iic (-2 * t)) =
        stdNormalTail (2 * t / σ) := by
      rw [← hmap_scale, Measure.real_def,
        Measure.map_apply (measurable_const_mul σ) measurableSet_Iic]
      have hpre_z : (fun z => σ * z) ⁻¹' Set.Iic (-2 * t) = Set.Iic (-(2 * t / σ)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic]
        constructor
        · intro hz
          rw [le_neg, div_le_iff₀ hσ_pos]
          linarith
        · intro hz
          rw [le_neg, div_le_iff₀ hσ_pos] at hz
          linarith
      rw [hpre_z]
      exact stdNormalCDF_neg (2 * t / σ)
    rw [htail_eq]
    let c : ℝ := Real.sqrt ((98 : ℝ) / 97)
    have hc1 : 1 ≤ c := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hc_le : c ≤ 2 / σ := by
      have hsq : c ^ 2 ≤ (2 / σ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), div_pow, hσ_sq]
        rw [le_div_iff₀ hv_pos]
        nlinarith
      have hpos2 : 0 ≤ 2 / σ := by positivity
      by_contra hlt
      push Not at hlt
      have : (2 / σ) ^ 2 < c ^ 2 := by nlinarith
      linarith
    have hmono : stdNormalTail (2 * t / σ) ≤ stdNormalTail (c * t) := by
      refine measureReal_mono fun u hu => ?_
      simp only [Set.mem_Ici] at hu ⊢
      have hct : c * t ≤ 2 * t / σ := by
        calc c * t ≤ (2 / σ) * t := mul_le_mul_of_nonneg_right hc_le (by linarith)
          _ = 2 * t / σ := by ring
      exact hct.trans hu
    have hmills := mills_ratio_bound ht hc1
    have hcsq : c ^ 2 = (98 : ℝ) / 97 := Real.sq_sqrt (by norm_num)
    rw [hcsq] at hmills
    exact hmono.trans hmills

private lemma simesProb_eight_le {S : Matrix (Fin 8) (Fin 8) ℝ} (hS : IsCorrMatrix S) :
    simesProb 8 (stdNormalCDF (-160)) S ≤ (41 / 40 : ℝ) * stdNormalCDF (-160) := by
  let q : ℝ := stdNormalCDF (-160)
  have hq_pos : 0 < q := stdNormalCDF_pos (-160)
  have hq_eq_tail : q = stdNormalTail 160 := stdNormalCDF_neg 160
  have hq_lt_half : q < 1 / 2 := by
    rw [← stdNormalCDF_zero]
    exact stdNormalCDF_strictMono (by norm_num)
  have hq1 : q < 1 := by linarith
  let E : Fin 8 → Fin 8 → Prop := fun a b => (48 : ℝ) / 49 < S a b
  let Reach : Fin 8 → Fin 8 → Prop := fun a b =>
    ∃ n : ℕ, ∃ f : ℕ → Fin 8, f 0 = a ∧ f n = b ∧ ∀ k < n, E (f k) (f (k + 1))
  have hReach_refl : ∀ a : Fin 8, Reach a a := fun a =>
    ⟨0, fun _ => a, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  have hEsym : ∀ a b : Fin 8, E a b → E b a := by
    intro a b hab
    have hsym : S b a = S a b := by
      have h := congrFun (congrFun hS.1.isHermitian.eq a) b
      simpa using h
    simpa [E, hsym] using hab
  have hReach_symm : ∀ a b : Fin 8, Reach a b → Reach b a := by
    rintro a b ⟨n, f, hf0, hfn, hstep⟩
    refine ⟨n, fun k => f (n - k), ?_, ?_, ?_⟩
    · simp [hfn]
    · simp [hf0]
    · intro k hk
      dsimp only
      have h1 : n - k = (n - (k + 1)) + 1 := by omega
      rw [h1]
      exact hEsym _ _ (hstep (n - (k + 1)) (by omega))
  have hReach_trans : ∀ a b c : Fin 8, Reach a b → Reach b c → Reach a c := by
    rintro a b c ⟨n₁, f₁, hf₁0, hf₁n, hstep₁⟩ ⟨n₂, f₂, hf₂0, hf₂n, hstep₂⟩
    refine ⟨n₁ + n₂, fun k => if k ≤ n₁ then f₁ k else f₂ (k - n₁), ?_, ?_, ?_⟩
    · simp [hf₁0]
    · by_cases h0 : n₂ = 0
      · subst h0
        simp [hf₁n, hf₂n.symm, hf₂0]
      · have hnot : ¬ n₁ + n₂ ≤ n₁ := by omega
        simp [hnot, hf₂n]
    · intro k hk
      by_cases hk_lt : k < n₁
      · have hk1 : k + 1 ≤ n₁ := by omega
        simp [hk_lt.le, hk1]
        exact hstep₁ k hk_lt
      · by_cases hk_eq : k = n₁
        · subst hk_eq
          have hk1 : ¬ k + 1 ≤ k := by omega
          have hsub : k + 1 - k = 1 := by omega
          simp [hk1, hsub, hf₁n, hf₂0.symm]
          exact hstep₂ 0 (by omega)
        · have hk_gt : ¬ k ≤ n₁ := by omega
          have hk1_gt : ¬ k + 1 ≤ n₁ := by omega
          have hsub : k + 1 - n₁ = (k - n₁) + 1 := by omega
          simp [hk_gt, hk1_gt, hsub]
          exact hstep₂ (k - n₁) (by omega)
  let comp : Fin 8 → Finset (Fin 8) := fun i =>
    Finset.univ.filter (fun j => Reach i j)
  have hcomp_eq : ∀ i j : Fin 8, Reach i j → comp i = comp j := by
    intro i j hij
    ext k
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => hReach_trans j i k (hReach_symm i j hij) hik,
           fun hjk => hReach_trans i j k hij hjk⟩
  let parts : Finset (Finset (Fin 8)) := Finset.univ.image comp
  have hparts_nonempty : ∀ g ∈ parts, g.Nonempty := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hReach_refl i⟩⟩
  have hparts_nonneg : ∀ g ∈ parts, ∀ a ∈ g, ∀ b ∈ g, 0 ≤ S a b := by
    intro g hg a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    have hia : Reach i a := (Finset.mem_filter.mp ha).2
    have hib : Reach i b := (Finset.mem_filter.mp hb).2
    exact high_corr_reach_nonneg hS a b (hReach_trans a i b (hReach_symm i a hia) hib)
  have hparts_disj : (parts : Set (Finset (Fin 8))).PairwiseDisjoint id := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    have h1 : Reach i₁ k := (Finset.mem_filter.mp hk₁).2
    have h2 : Reach i₂ k := (Finset.mem_filter.mp hk₂).2
    exact hne (hcomp_eq i₁ i₂ (hReach_trans i₁ k i₂ h1 (hReach_symm i₂ k h2)))
  have hparts_cover : parts.biUnion id = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨comp j, Finset.mem_image_of_mem comp (Finset.mem_univ j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hReach_refl j⟩⟩
  have hcard_sum : ∑ g ∈ parts, g.card = 8 := by
    have h1 : (parts.biUnion id).card = ∑ g ∈ parts, g.card := Finset.card_biUnion hparts_disj
    rw [hparts_cover, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let badPairs : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ S p.1 p.2 ≤ (48 : ℝ) / 49)
  let E_g : Finset (Fin 8) → Set (EuclideanSpace ℝ (Fin 8)) := fun g =>
    {x : EuclideanSpace ℝ (Fin 8) | ∃ r ∈ Finset.Icc 1 g.card,
      r ≤ (g.filter (fun i => stdNormalCDF (x i) ≤ (r : ℝ) * q / 8)).card}
  let E_pair : Fin 8 × Fin 8 → Set (EuclideanSpace ℝ (Fin 8)) := fun p =>
    {x : EuclideanSpace ℝ (Fin 8) | x p.1 + x p.2 ≤ -2 * 160}
  have hsubset :
      {x : EuclideanSpace ℝ (Fin 8) | 0 < bhRejections 8 q (fun i => stdNormalCDF (x i))} ⊆
        (⋃ g ∈ parts, E_g g) ∪ (⋃ p ∈ badPairs, E_pair p) := by
    intro x hx
    change 0 < bhRejections 8 q (fun i => stdNormalCDF (x i)) at hx
    rw [bhRejections_eq_aux] at hx
    set R := bhRejectionsAux 8 (q / 8) (fun i => stdNormalCDF (x i))
    have hx_pos : 1 ≤ R := hx
    have hR_le : R ≤ 8 := bhRejectionsAux_le 8 (q / 8) _
    have hR_card : (Finset.univ.filter (fun i : Fin 8 =>
        stdNormalCDF (x i) ≤ (R : ℝ) * (q / 8))).card = R :=
      bhRejectionsAux_card_eq (by positivity) hx
    let T := Finset.univ.filter (fun i : Fin 8 => stdNormalCDF (x i) ≤ (R : ℝ) * (q / 8))
    have hT_card : T.card = R := hR_card
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hinside : ∃ g ∈ parts, T ⊆ g
    · left
      obtain ⟨g, hg, hTg⟩ := hinside
      refine Set.mem_iUnion₂.mpr ⟨g, hg, ?_⟩
      have hRg : R ≤ g.card := by
        rw [← hT_card]
        exact Finset.card_le_card hTg
      refine ⟨R, Finset.mem_Icc.mpr ⟨hx_pos, hRg⟩, ?_⟩
      have hfilt : T ⊆ g.filter (fun i => stdNormalCDF (x i) ≤ (R : ℝ) * q / 8) := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨hTg hi, ?_⟩
        have hi' := (Finset.mem_filter.mp hi).2
        linarith
      calc R = T.card := hT_card.symm
        _ ≤ (g.filter (fun i => stdNormalCDF (x i) ≤ (R : ℝ) * q / 8)).card :=
            Finset.card_le_card hfilt
    · right
      obtain ⟨i, hi⟩ := hT_nonempty
      have hcomp_i : comp i ∈ parts := Finset.mem_image_of_mem comp (Finset.mem_univ i)
      have hnot_sub : ¬ T ⊆ comp i := fun hsub => hinside ⟨comp i, hcomp_i, hsub⟩
      obtain ⟨j, hj, hj_not⟩ := Finset.not_subset.mp hnot_sub
      have hnot_reach : ¬ Reach i j := by
        intro hreach
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hreach⟩)
      have hne_ij : i ≠ j := by
        rintro rfl
        exact hnot_reach (hReach_refl i)
      have hle_q : ∀ k ∈ T, x k ≤ -160 := by
        intro k hk
        have hk_p : stdNormalCDF (x k) ≤ (R : ℝ) * (q / 8) := (Finset.mem_filter.mp hk).2
        have hR_real : (R : ℝ) ≤ 8 := by exact_mod_cast hR_le
        have hq_le : stdNormalCDF (x k) ≤ stdNormalCDF (-160) := by
          calc stdNormalCDF (x k) ≤ (R : ℝ) * (q / 8) := hk_p
            _ ≤ 8 * (q / 8) := by gcongr
            _ = q := by ring
        by_contra hgt
        push Not at hgt
        have := stdNormalCDF_strictMono hgt
        linarith
      have hxi := hle_q i hi
      have hxj := hle_q j hj
      rcases lt_or_gt_of_ne hne_ij with hlt | hlt
      · refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, ?_⟩
        · by_contra hgt
          push Not at hgt
          exact hnot_reach ⟨1, fun k => if k = 0 then i else j, rfl, rfl, fun k hk => by
            have hk0 : k = 0 := by omega
            subst hk0
            exact hgt⟩
        · change x i + x j ≤ -2 * 160
          linarith
      · refine Set.mem_iUnion₂.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, ?_⟩
        · by_contra hgt
          push Not at hgt
          exact hnot_reach (hReach_symm j i ⟨1, fun k => if k = 0 then j else i, rfl, rfl,
            fun k hk => by
              have hk0 : k = 0 := by omega
              subst hk0
              exact hgt⟩)
        · change x j + x i ≤ -2 * 160
          linarith
  let μ := (multivariateGaussian 0 S : Measure (EuclideanSpace ℝ (Fin 8)))
  have hbound_g : ∑ g ∈ parts, μ.real (E_g g) ≤ q := by
    calc ∑ g ∈ parts, μ.real (E_g g)
        ≤ ∑ g ∈ parts, (g.card : ℝ) * q / 8 := by
            refine Finset.sum_le_sum fun g hg => ?_
            exact simes_component_le hq_pos hq1 hS g (hparts_nonempty g hg)
              (hparts_nonneg g hg)
      _ = ((∑ g ∈ parts, g.card : ℕ) : ℝ) * q / 8 := by
            push_cast
            simp only [Finset.sum_mul, Finset.sum_div]
      _ = q := by
            rw [hcard_sum]
            norm_num
  have hbound_pairs : ∑ p ∈ badPairs, μ.real (E_pair p) ≤
      56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q := by
    have hle_each : ∀ p ∈ badPairs,
        μ.real (E_pair p) ≤ 2 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q := by
      intro p hp
      have hcorr : S p.1 p.2 ≤ (48 : ℝ) / 49 := (Finset.mem_filter.mp hp).2.2
      have := two_coord_tail_le hS hcorr (by norm_num : (1 : ℝ) ≤ 160)
      rwa [← hq_eq_tail] at this
    have hcard_pairs : badPairs.card ≤ 28 := by
      have hsub_p : badPairs ⊆ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2) := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
      have h28 : (Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2)).card = 28 := by
        decide
      exact (Finset.card_le_card hsub_p).trans_eq h28
    calc ∑ p ∈ badPairs, μ.real (E_pair p)
        ≤ ∑ _p ∈ badPairs, 2 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q :=
            Finset.sum_le_sum hle_each
      _ = (badPairs.card : ℝ) * (2 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 28 * (2 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q) := by
            gcongr
            exact_mod_cast hcard_pairs
      _ = 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q := by ring
  have hsimes_le : simesProb 8 q S ≤
      (1 + 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2))) * q := by
    calc simesProb 8 q S
        = μ.real {x : EuclideanSpace ℝ (Fin 8) | 0 < bhRejections 8 q (fun i => stdNormalCDF (x i))} := rfl
      _ ≤ μ.real ((⋃ g ∈ parts, E_g g) ∪ (⋃ p ∈ badPairs, E_pair p)) :=
          measureReal_mono hsubset
      _ ≤ μ.real (⋃ g ∈ parts, E_g g) + μ.real (⋃ p ∈ badPairs, E_pair p) :=
          measureReal_union_le _ _
      _ ≤ (∑ g ∈ parts, μ.real (E_g g)) + (∑ p ∈ badPairs, μ.real (E_pair p)) :=
          add_le_add (measureReal_biUnion_finset_le parts E_g)
            (measureReal_biUnion_finset_le badPairs E_pair)
      _ ≤ q + 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) * q :=
          add_le_add hbound_g hbound_pairs
      _ = (1 + 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2))) * q := by ring
  have hexp_lt : 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) < 1 / 40 := by
    have hexp_arg : (131 : ℝ) ≤ ((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2 := by norm_num
    have hexp_le : Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) ≤ Real.exp (-131) := by
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp131 : (2 : ℝ) ^ (131 : ℕ) < Real.exp 131 := by
      have hpow : (2 : ℝ) ^ (131 : ℕ) < (Real.exp 1) ^ (131 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      rwa [← Real.exp_nat_mul, mul_one] at hpow
    have hinv : Real.exp (-131) < ((2 : ℝ) ^ (131 : ℕ))⁻¹ := by
      rw [Real.exp_neg]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (131 : ℕ) := by positivity
      simpa using inv_strictAnti₀ hpow_pos hexp131
    have hnum : 56 * ((2 : ℝ) ^ (131 : ℕ))⁻¹ < 1 / 40 := by norm_num
    linarith
  have hcoef : 1 + 56 * Real.exp (-(((98 : ℝ) / 97 - 1) * 160 ^ 2 / 2)) ≤ (41 / 40 : ℝ) := by
    linarith
  exact hsimes_le.trans (mul_le_mul_of_nonneg_right hcoef hq_pos.le)

end DimensionEightBound

section CounterexampleLowerBound

private def uEx : Fin 8 → ℝ := ![1, 1, 1, -1, -1, -1, -1, 1]

private def SEx : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j => uEx i * uEx j)

private lemma isCorrMatrix_SEx : IsCorrMatrix SEx := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [SEx, mul_comm]
    · intro x
      have hsum : star x ⬝ᵥ SEx *ᵥ x = (∑ i : Fin 8, uEx i * x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, SEx, Matrix.of_apply, star_trivial]
        calc ∑ i : Fin 8, x i * ∑ j : Fin 8, uEx i * uEx j * x j
            = ∑ i : Fin 8, ∑ j : Fin 8, (uEx i * x i) * (uEx j * x j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
          _ = (∑ i : Fin 8, uEx i * x i) * (∑ j : Fin 8, uEx j * x j) := by
                rw [Finset.sum_mul_sum]
          _ = (∑ i : Fin 8, uEx i * x i) ^ 2 := by ring
      rw [hsum]
      positivity
  · intro i
    fin_cases i <;> simp [SEx, uEx]

private lemma map_uEx_eq_multivariateGaussian :
    (gaussianReal 0 1).map (fun z : ℝ => WithLp.toLp 2 (fun i : Fin 8 => uEx i * z)) =
      multivariateGaussian 0 SEx := by
  let L_u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 uEx)
  have hL_eq : (fun z : ℝ => WithLp.toLp 2 (fun i : Fin 8 => uEx i * z)) = ⇑L_u := by
    ext z i
    simp [L_u, smul_eq_mul, mul_comm]
  rw [hL_eq]
  refine Measure.ext_of_charFun ?_
  ext t
  let ν := (gaussianReal 0 1).map L_u
  let μ := (multivariateGaussian 0 SEx : Measure (EuclideanSpace ℝ (Fin 8)))
  have : IsGaussian μ := inferInstance
  have : IsGaussian ν := isGaussian_map L_u
  rw [IsGaussian.charFun_eq (μ := ν) t, IsGaussian.charFun_eq (μ := μ) t]
  have hint_nu : ν[fun x => ⟪t, x⟫] = 0 := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 8) => ⟪t, x⟫) :=
      (continuous_const.inner continuous_id).measurable
    rw [integral_map L_u.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
    have hcomp : (fun z : ℝ => ⟪t, L_u z⟫) = fun z => (∑ i : Fin 8, t i * uEx i) * z := by
      ext z
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L_u,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcomp, integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hvar_nu : Var[fun x => ⟪t, x⟫; ν] = (∑ i : Fin 8, t i * uEx i) ^ 2 := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 8) => ⟪t, x⟫) :=
      (continuous_const.inner continuous_id).measurable
    rw [variance_map hm.aemeasurable L_u.continuous.measurable.aemeasurable]
    have hcomp : (fun x => ⟪t, x⟫) ∘ L_u = fun z => (∑ i : Fin 8, t i * uEx i) * z := by
      ext z
      simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L_u,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcomp, variance_const_mul, variance_fun_id_gaussianReal]
    simp
  have hlaw_id : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hmem : ∀ k : Fin 8, MemLp (fun x : EuclideanSpace ℝ (Fin 8) => x k) 2 μ :=
    fun k => (hlaw_id.map (EuclideanSpace.proj k)).memLp_two
  have hint_k : ∀ k : Fin 8, ∫ x : EuclideanSpace ℝ (Fin 8), x k ∂μ = 0 := by
    intro k
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) isCorrMatrix_SEx.1 (i := k)
    have h1 : (∫ x : EuclideanSpace ℝ (Fin 8), x k ∂μ) =
        ∫ z : ℝ, z ∂(μ.map (fun x : EuclideanSpace ℝ (Fin 8) => x k)) :=
      (integral_map ((EuclideanSpace.proj k).continuous.measurable.aemeasurable)
        measurable_id.aestronglyMeasurable).symm
    rw [h1, hmp.map_eq, integral_id_gaussianReal]
    rfl
  have hint_mu : μ[fun x => ⟪t, x⟫] = 0 := by
    have hsum_fn : (fun x : EuclideanSpace ℝ (Fin 8) => ⟪t, x⟫) =
        fun x => ∑ i : Fin 8, t i * x i := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_fn, integral_finsetSum _ fun i _ => ((hmem i).integrable one_le_two).const_mul (t i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hint_k i, mul_zero]
  have hvar_mu : Var[fun x => ⟪t, x⟫; μ] = (∑ i : Fin 8, t i * uEx i) ^ 2 := by
    have hsum_fn : (fun x : EuclideanSpace ℝ (Fin 8) => ⟪t, x⟫) =
        fun x => ∑ i : Fin 8, t i * x i := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_fn]
    have hmem_sum : MemLp (fun x : EuclideanSpace ℝ (Fin 8) => ∑ i : Fin 8, t i * x i) 2 μ :=
      memLp_finsetSum _ fun i _ => (hmem i).const_mul (t i)
    rw [variance_eq_integral hmem_sum.aemeasurable]
    have hmean_sum : ∫ x : EuclideanSpace ℝ (Fin 8), (∑ i : Fin 8, t i * x i) ∂μ = 0 := by
      simpa [hsum_fn] using hint_mu
    rw [hmean_sum]
    simp only [sub_zero]
    have hsq_eq : (fun x : EuclideanSpace ℝ (Fin 8) => (∑ i : Fin 8, t i * x i) ^ 2) =
        fun x => ∑ i : Fin 8, ∑ j : Fin 8, (t i * t j) * (x i * x j) := by
      ext x
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hint_ij : ∀ i j : Fin 8, ∫ x : EuclideanSpace ℝ (Fin 8), x i * x j ∂μ = uEx i * uEx j := by
      intro i j
      have hcov := covariance_eval_multivariateGaussian (μ := 0) isCorrMatrix_SEx.1 i j
      rw [covariance_eq_sub (hmem i) (hmem j), hint_k i, hint_k j, mul_zero, sub_zero] at hcov
      simpa [SEx, Matrix.of_apply] using hcov
    rw [hsq_eq, integral_finsetSum _ fun i _ => ?_]
    · calc ∑ i : Fin 8, ∫ x : EuclideanSpace ℝ (Fin 8),
              ∑ j : Fin 8, t i * t j * (x i * x j) ∂μ
          = ∑ i : Fin 8, ∑ j : Fin 8,
              ∫ x : EuclideanSpace ℝ (Fin 8), t i * t j * (x i * x j) ∂μ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact integral_finsetSum _ fun j _ =>
                ((hmem i).integrable_mul (hmem j)).const_mul (t i * t j)
        _ = ∑ i : Fin 8, ∑ j : Fin 8, (t i * t j) * (uEx i * uEx j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul, hint_ij i j]
        _ = (∑ i : Fin 8, t i * uEx i) * (∑ j : Fin 8, t j * uEx j) := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = (∑ i : Fin 8, t i * uEx i) ^ 2 := by ring
    · exact integrable_finsetSum _ fun j _ =>
        ((hmem i).integrable_mul (hmem j)).const_mul (t i * t j)
  simp only [integral_complex_ofReal, hint_nu, hint_mu, hvar_nu, hvar_mu]

private def I₀Ex : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}

private noncomputable def aEx (q : ℝ) : Fin 8 → ℝ → ℝ := fun i x =>
  if i = 6 then (if 1 - 3 * (q / 8) ≤ stdNormalCDF x then 1 else 9 * (q / 8) / 2)
  else if i = 7 then (if stdNormalCDF x < 1 - 3 * (q / 8) then 9 * (q / 8) / 2 else 1)
  else 0

private noncomputable def pEx (q : ℝ) : ℝ → Fin 8 → ℝ := fun z i =>
  if i ∈ I₀Ex then stdNormalCDF (uEx i * z) else aEx q i (uEx i * z)

private lemma measurable_pEq (q : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 8) =>
      bhFDP 8 q I₀Ex (fun i => if i ∈ I₀Ex then stdNormalCDF (x i) else aEx q i (x i))) := by
  let I₀ := I₀Ex
  let a := aEx q
  let p_eq : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
    bhFDP 8 q I₀ (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i))
  change Measurable p_eq
  have hm_coord : ∀ i : Fin 8,
      Measurable (fun x : EuclideanSpace ℝ (Fin 8) =>
        if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) := by
    intro i
    by_cases hi : i ∈ I₀
    · simp only [hi, ↓reduceIte]
      exact stdNormalCDF_continuous.measurable.comp (EuclideanSpace.proj i).continuous.measurable
    · simp only [hi, ↓reduceIte]
      have ha_m : Measurable (a i) := by
        by_cases h6 : i = 6
        · subst h6
          change Measurable (fun x : ℝ =>
            if 1 - 3 * (q / 8) ≤ stdNormalCDF x then 1 else 9 * (q / 8) / 2)
          exact Measurable.ite (stdNormalCDF_continuous.measurable measurableSet_Ici)
            measurable_const measurable_const
        · by_cases h7 : i = 7
          · subst h7
            change Measurable (fun x : ℝ =>
              if stdNormalCDF x < 1 - 3 * (q / 8) then 9 * (q / 8) / 2 else 1)
            exact Measurable.ite (stdNormalCDF_continuous.measurable measurableSet_Iio)
              measurable_const measurable_const
          · have h_eq0 : a i = fun _ : ℝ => (0 : ℝ) := by
              ext x
              simp [a, aEx, h6, h7]
            rw [h_eq0]
            exact measurable_const
      exact ha_m.comp (EuclideanSpace.proj i).continuous.measurable
  have hm_R : Measurable (fun x : EuclideanSpace ℝ (Fin 8) =>
      bhRejections 8 q (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i))) := by
    simp_rw [bhRejections_eq_aux]
    exact measurable_bhRejectionsAux (q / 8) hm_coord
  have hm_card : ∀ r : ℕ, Measurable (fun x : EuclideanSpace ℝ (Fin 8) =>
      ((I₀.filter (fun i => (if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) ≤
        (r : ℝ) * q / 8)).card : ℝ) / (r : ℝ)) := by
    intro r
    refine Measurable.div_const ?_ (r : ℝ)
    have hce : (fun x : EuclideanSpace ℝ (Fin 8) =>
        ((I₀.filter (fun i => (if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) ≤
          (r : ℝ) * q / 8)).card : ℝ)) =
        fun x => ∑ i ∈ I₀, if (if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) ≤
          (r : ℝ) * q / 8 then (1 : ℝ) else 0 := by
      ext x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hce]
    refine Finset.measurable_sum I₀ fun i _ => ?_
    exact Measurable.ite ((hm_coord i) measurableSet_Iic) measurable_const measurable_const
  have hfdp_eq : p_eq = fun x => ∑ r ∈ Finset.range 9,
      if bhRejections 8 q (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) = r then
        if r = 0 then (0 : ℝ) else
          ((I₀.filter (fun i => (if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) ≤
            (r : ℝ) * q / 8)).card : ℝ) / r
      else 0 := by
    ext x
    have hle8 : bhRejections 8 q (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)) ≤ 8 := by
      rw [bhRejections_eq_aux]
      exact bhRejectionsAux_le 8 (q / 8) _
    rw [Finset.sum_eq_single_of_mem
      (bhRejections 8 q (fun i => if i ∈ I₀ then stdNormalCDF (x i) else a i (x i)))
      (Finset.mem_range.mpr (by omega))]
    · simp [p_eq, bhFDP]
    · intro r _ hne
      simp [hne.symm]
  rw [hfdp_eq]
  refine Finset.measurable_sum (Finset.range 9) fun r _ => ?_
  refine Measurable.ite (hm_R (measurableSet_singleton r)) ?_ measurable_const
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp [hr0]
    exact hm_card r

private lemma pEx_simp (q : ℝ) (z : ℝ) (i : Fin 8) :
    pEx q z i =
      match i with
      | 0 | 1 | 2 => stdNormalCDF z
      | 3 | 4 | 5 => 1 - stdNormalCDF z
      | 6 => if stdNormalCDF z ≤ 3 * (q / 8) then 1 else 9 * (q / 8) / 2
      | 7 => if stdNormalCDF z < 1 - 3 * (q / 8) then 9 * (q / 8) / 2 else 1 := by
  have h_one_minus : stdNormalCDF (-z) = 1 - stdNormalCDF z := by
    linarith [stdNormalCDF_neg z, stdNormalCDF_add_tail z]
  fin_cases i
  · simp [pEx, I₀Ex, uEx]
  · simp [pEx, I₀Ex, uEx]
  · simp [pEx, I₀Ex, uEx]
  · simp [pEx, I₀Ex, uEx, h_one_minus]
  · simp [pEx, I₀Ex, uEx, h_one_minus]
  · simp [pEx, I₀Ex, uEx, h_one_minus]
  · have h6 : (6 : Fin 8) ∉ I₀Ex := by decide
    have h6_neg : (1 - 3 * (q / 8) ≤ stdNormalCDF (-z)) ↔ stdNormalCDF z ≤ 3 * (q / 8) := by
      rw [h_one_minus]
      constructor <;> intro hz <;> linarith
    have hu6 : uEx 6 = -1 := by simp [uEx]
    dsimp only [pEx, aEx]
    simp [h6, hu6, h6_neg]
  · have h7 : (7 : Fin 8) ∉ I₀Ex := by decide
    simp [pEx, h7, uEx, aEx]

private lemma fdr_eight_lower_of_params (q : ℝ) (hq_pos : 0 < q) (hq_lt_half : q < 1 / 2) :
    let I₀ : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
    let h : ℝ := q / 8
    let lam : ℝ := 9 * h / 2
    let a : Fin 8 → ℝ → ℝ := fun i x =>
      if i = 6 then (if 1 - 3 * h ≤ stdNormalCDF x then 1 else lam)
      else if i = 7 then (if stdNormalCDF x < 1 - 3 * h then lam else 1)
      else 0
    I₀.Nonempty ∧
      (∀ i : Fin 8, Measurable (a i) ∧ Monotone (a i) ∧ ∀ x, a i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (21 / 20 : ℝ) * q ≤ bhFDR 8 q SEx I₀ a := by
  intro I₀ h lam a
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < 1 / 16 := by
    change q / 8 < 1 / 16
    linarith
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam_le : lam ≤ 1 := by
    change 9 * h / 2 ≤ 1
    linarith
  refine ⟨⟨0, by decide⟩, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · by_cases h6 : i = 6
      · subst h6
        simp only [a, ↓reduceIte]
        exact Measurable.ite (stdNormalCDF_continuous.measurable measurableSet_Ici)
          measurable_const measurable_const
      · by_cases h7 : i = 7
        · subst h7
          simp only [a, ↓reduceIte, h6]
          exact Measurable.ite (stdNormalCDF_continuous.measurable measurableSet_Iio)
            measurable_const measurable_const
        · simp only [a, h6, ↓reduceIte, h7]
          exact measurable_const
    · intro x y hxy
      have hcdf : stdNormalCDF x ≤ stdNormalCDF y := stdNormalCDF_mono hxy
      by_cases h6 : i = 6
      · subst h6
        simp only [a, ↓reduceIte]
        split_ifs with hx hy hy
        · exact le_rfl
        · linarith
        · exact hlam_le
        · exact le_rfl
      · by_cases h7 : i = 7
        · subst h7
          simp only [a, ↓reduceIte, h6]
          split_ifs with hx hy hy
          · exact le_rfl
          · exact hlam_le
          · linarith
          · exact le_rfl
        · simp [a, h6, h7]
    · intro x
      by_cases h6 : i = 6
      · subst h6
        simp only [a, ↓reduceIte]
        split_ifs <;> simp [hlam_nn, hlam_le]
      · by_cases h7 : i = 7
        · subst h7
          simp only [a, ↓reduceIte, h6]
          split_ifs <;> simp [hlam_nn, hlam_le]
        · simp [a, h6, h7]
  · change (21 / 20 : ℝ) * q ≤ bhFDR 8 q SEx I₀Ex (aEx q)
    let p_ex := pEx q
    let p_eq : (EuclideanSpace ℝ (Fin 8)) → ℝ := fun x =>
      bhFDP 8 q I₀Ex (fun i => if i ∈ I₀Ex then stdNormalCDF (x i) else aEx q i (x i))
    have hp_meas : Measurable p_eq := measurable_pEq q
    have hmap_ex : bhFDR 8 q SEx I₀Ex (aEx q) = ∫ z : ℝ, bhFDP 8 q I₀Ex (p_ex z) ∂(gaussianReal 0 1) := by
      change ∫ x : EuclideanSpace ℝ (Fin 8), p_eq x ∂(multivariateGaussian 0 SEx) = _
      rw [← map_uEx_eq_multivariateGaussian,
        integral_map (by fun_prop) hp_meas.aestronglyMeasurable]
      rfl
    rw [hmap_ex]
    have hp_ex_meas : Measurable (fun z : ℝ => bhFDP 8 q I₀Ex (p_ex z)) := by
      have hcomp : (fun z : ℝ => bhFDP 8 q I₀Ex (p_ex z)) =
          p_eq ∘ (fun z : ℝ => WithLp.toLp 2 (fun i : Fin 8 => uEx i * z)) := rfl
      rw [hcomp]
      exact hp_meas.comp (by fun_prop)
    have hp_ex_nn : ∀ z : ℝ, 0 ≤ bhFDP 8 q I₀Ex (p_ex z) := by
      intro z
      dsimp only [bhFDP]
      split_ifs <;> positivity
    have hp_ex_le1 : ∀ z : ℝ, bhFDP 8 q I₀Ex (p_ex z) ≤ 1 := by
      intro z
      dsimp only [bhFDP]
      split_ifs with hr0
      · norm_num
      · set R := bhRejections 8 q (p_ex z)
        have hR_pos : 0 < R := Nat.pos_of_ne_zero hr0
        have hR_card : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (R : ℝ) * (q / 8))).card =
            R := by
          have hR_eq : R = bhRejectionsAux 8 (q / 8) (p_ex z) := by
            simpa using bhRejections_eq_aux 8 q (p_ex z)
          rw [hR_eq]
          exact bhRejectionsAux_card_eq (by positivity) (by rwa [← hR_eq])
        have hsub : I₀Ex.filter (fun i => p_ex z i ≤ (R : ℝ) * q / 8) ⊆
            Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (R : ℝ) * (q / 8)) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ i, by linarith⟩
        have hle_R : ((I₀Ex.filter (fun i => p_ex z i ≤ (R : ℝ) * q / 8)).card : ℝ) ≤ R := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq hR_card
        rw [div_le_one (by exact_mod_cast hR_pos)]
        exact hle_R
    have hp_ex_int : Integrable (fun z : ℝ => bhFDP 8 q I₀Ex (p_ex z)) (gaussianReal 0 1) := by
      refine Integrable.of_bound hp_ex_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (hp_ex_nn z)]
      exact hp_ex_le1 z
    let S₁ : Set ℝ := {z : ℝ | stdNormalCDF z ∈ Set.Ioc 0 (3 * h)}
    let S₂ : Set ℝ := {z : ℝ | stdNormalCDF z ∈ Set.Ioc (3 * h) (5 * h)}
    let S₃ : Set ℝ := {z : ℝ | stdNormalCDF z ∈ Set.Ico (1 - 5 * h) (1 - 3 * h)}
    let S₄ : Set ℝ := {z : ℝ | stdNormalCDF z ∈ Set.Ico (1 - 3 * h) 1}
    have hm_S₁ : MeasurableSet S₁ := stdNormalCDF_continuous.measurable measurableSet_Ioc
    have hm_S₂ : MeasurableSet S₂ := stdNormalCDF_continuous.measurable measurableSet_Ioc
    have hm_S₃ : MeasurableSet S₃ := stdNormalCDF_continuous.measurable measurableSet_Ico
    have hm_S₄ : MeasurableSet S₄ := stdNormalCDF_continuous.measurable measurableSet_Ico
    have hp_ex_simp : ∀ z : ℝ, ∀ i : Fin 8, p_ex z i =
        match i with
        | 0 | 1 | 2 => stdNormalCDF z
        | 3 | 4 | 5 => 1 - stdNormalCDF z
        | 6 => if stdNormalCDF z ≤ 3 * h then 1 else lam
        | 7 => if stdNormalCDF z < 1 - 3 * h then lam else 1 := fun z i => pEx_simp q z i
    have hval_S₁ : ∀ z ∈ S₁, bhFDP 8 q I₀Ex (p_ex z) = 1 := by
      intro z hz
      have hU0 : 0 < stdNormalCDF z := hz.1
      have hU3 : stdNormalCDF z ≤ 3 * h := hz.2
      have hR_eq : bhRejections 8 q (p_ex z) = 3 := by
        rw [bhRejections_eq_aux]
        apply le_antisymm
        · refine Finset.sup_le fun r hr => ?_
          dsimp only [id_eq]
          rw [Finset.mem_filter, Finset.mem_range] at hr
          by_contra hr_gt
          push Not at hr_gt
          have hcard_le : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 3 := by
            have hsub : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
                ({0, 1, 2, 7} : Finset (Fin 8)) := by
              intro i hi
              rw [Finset.mem_filter] at hi
              have hle8 : (r : ℝ) * (q / ((8 : ℕ) : ℝ)) ≤ 8 * h := by
                have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
                dsimp only [h]
                norm_num
                gcongr
              have hi_le : p_ex z i ≤ 8 * h := hi.2.trans hle8
              fin_cases i
              · simp
              · simp
              · simp
              · rw [hp_ex_simp] at hi_le; linarith
              · rw [hp_ex_simp] at hi_le; linarith
              · rw [hp_ex_simp] at hi_le; linarith
              · rw [hp_ex_simp] at hi_le
                simp [hU3] at hi_le
                linarith
              · simp
            by_cases hr4 : r = 4
            · subst hr4
              have hsub3 : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((4 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
                  ({0, 1, 2} : Finset (Fin 8)) := by
                intro i hi
                have hmem := hsub hi
                rcases Finset.mem_insert.mp hmem with rfl | hmem
                · simp
                · rcases Finset.mem_insert.mp hmem with rfl | hmem
                  · simp
                  · rcases Finset.mem_insert.mp hmem with rfl | hmem
                    · simp
                    · have hi7 : i = 7 := by simpa using hmem
                      subst hi7
                      have h7le := (Finset.mem_filter.mp hi).2
                      rw [hp_ex_simp] at h7le
                      have hlt13 : stdNormalCDF z < 1 - 3 * h := by linarith
                      simp only [hlt13, ↓reduceIte] at h7le
                      dsimp only [lam, h] at h7le
                      norm_num at h7le
                      linarith
              exact (Finset.card_le_card hsub3).trans (by decide)
            · have hr5 : 5 ≤ r := by omega
              have hle4 : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 4 :=
                (Finset.card_le_card hsub).trans (by decide)
              omega
          omega
        · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          have hsub3 : ({0, 1, 2} : Finset (Fin 8)) ⊆
              Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((3 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hi
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rcases Finset.mem_insert.mp hi with rfl | hi
              · rw [hp_ex_simp]; dsimp only [h] at *; linarith
              · have : i = 2 := by simpa using hi
                subst this
                rw [hp_ex_simp]; dsimp only [h] at *; linarith
          exact (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 8)).card).trans (Finset.card_le_card hsub3)
      dsimp only [bhFDP]
      rw [hR_eq]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      have hI0_eq : I₀Ex.filter (fun i => p_ex z i ≤ ((3 : ℕ) : ℝ) * q / ((8 : ℕ) : ℝ)) = {0, 1, 2} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex]
        · simp [I₀Ex]
      rw [hI0_eq, show ({0, 1, 2} : Finset (Fin 8)).card = 3 by decide]
      norm_num
    have hval_S₂ : ∀ z ∈ S₂, bhFDP 8 q I₀Ex (p_ex z) = 3 / 5 := by
      intro z hz
      have hU3 : 3 * h < stdNormalCDF z := hz.1
      have hU5 : stdNormalCDF z ≤ 5 * h := hz.2
      have hR_eq : bhRejections 8 q (p_ex z) = 5 := by
        rw [bhRejections_eq_aux]
        apply le_antisymm
        · refine Finset.sup_le fun r hr => ?_
          dsimp only [id_eq]
          rw [Finset.mem_filter, Finset.mem_range] at hr
          by_contra hr_gt
          push Not at hr_gt
          have hsub : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
              ({0, 1, 2, 6, 7} : Finset (Fin 8)) := by
            intro i hi
            rw [Finset.mem_filter] at hi
            have hle8 : (r : ℝ) * (q / ((8 : ℕ) : ℝ)) ≤ 8 * h := by
              have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
              dsimp only [h]
              norm_num
              gcongr
            have hi_le : p_ex z i ≤ 8 * h := hi.2.trans hle8
            fin_cases i
            · simp
            · simp
            · simp
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · simp
            · simp
          have hle5 : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 5 :=
            (Finset.card_le_card hsub).trans (by decide)
          omega
        · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          have hsub5 : ({0, 1, 2, 6, 7} : Finset (Fin 8)) ⊆
              Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((5 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            have hnot3 : ¬ stdNormalCDF z ≤ 3 * h := not_le_of_gt hU3
            have hlt13 : stdNormalCDF z < 1 - 3 * h := by linarith
            fin_cases i <;> simp at hi
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; simp [hnot3]; dsimp only [lam, h] at *; linarith
            · rw [hp_ex_simp]; simp [hlt13]; dsimp only [lam, h] at *; linarith
          exact (by decide : 5 ≤ ({0, 1, 2, 6, 7} : Finset (Fin 8)).card).trans (Finset.card_le_card hsub5)
      dsimp only [bhFDP]
      rw [hR_eq]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      have hI0_eq : I₀Ex.filter (fun i => p_ex z i ≤ ((5 : ℕ) : ℝ) * q / ((8 : ℕ) : ℝ)) = {0, 1, 2} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex]
        · simp [I₀Ex]
      rw [hI0_eq, show ({0, 1, 2} : Finset (Fin 8)).card = 3 by decide]
      norm_num
    have hval_S₃ : ∀ z ∈ S₃, bhFDP 8 q I₀Ex (p_ex z) = 3 / 5 := by
      intro z hz
      have hU5 : 1 - 5 * h ≤ stdNormalCDF z := hz.1
      have hU3 : stdNormalCDF z < 1 - 3 * h := hz.2
      have hR_eq : bhRejections 8 q (p_ex z) = 5 := by
        rw [bhRejections_eq_aux]
        apply le_antisymm
        · refine Finset.sup_le fun r hr => ?_
          dsimp only [id_eq]
          rw [Finset.mem_filter, Finset.mem_range] at hr
          by_contra hr_gt
          push Not at hr_gt
          have hsub : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
              ({3, 4, 5, 6, 7} : Finset (Fin 8)) := by
            intro i hi
            rw [Finset.mem_filter] at hi
            have hle8 : (r : ℝ) * (q / ((8 : ℕ) : ℝ)) ≤ 8 * h := by
              have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
              dsimp only [h]
              norm_num
              gcongr
            have hi_le : p_ex z i ≤ 8 * h := hi.2.trans hle8
            fin_cases i
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · simp
            · simp
            · simp
            · simp
            · simp
          have hle5 : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 5 :=
            (Finset.card_le_card hsub).trans (by decide)
          omega
        · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          have hsub5 : ({3, 4, 5, 6, 7} : Finset (Fin 8)) ⊆
              Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((5 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            have hnot3 : ¬ stdNormalCDF z ≤ 3 * h := by linarith
            fin_cases i <;> simp at hi
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; simp [hnot3]; dsimp only [lam, h] at *; linarith
            · rw [hp_ex_simp]; simp [hU3]; dsimp only [lam, h] at *; linarith
          exact (by decide : 5 ≤ ({3, 4, 5, 6, 7} : Finset (Fin 8)).card).trans (Finset.card_le_card hsub5)
      dsimp only [bhFDP]
      rw [hR_eq]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      have hI0_eq : I₀Ex.filter (fun i => p_ex z i ≤ ((5 : ℕ) : ℝ) * q / ((8 : ℕ) : ℝ)) = {3, 4, 5} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex]
        · simp [I₀Ex]
      rw [hI0_eq, show ({3, 4, 5} : Finset (Fin 8)).card = 3 by decide]
      norm_num
    have hval_S₄ : ∀ z ∈ S₄, bhFDP 8 q I₀Ex (p_ex z) = 1 := by
      intro z hz
      have hU3 : 1 - 3 * h ≤ stdNormalCDF z := hz.1
      have hU1 : stdNormalCDF z < 1 := hz.2
      have hR_eq : bhRejections 8 q (p_ex z) = 3 := by
        rw [bhRejections_eq_aux]
        apply le_antisymm
        · refine Finset.sup_le fun r hr => ?_
          dsimp only [id_eq]
          rw [Finset.mem_filter, Finset.mem_range] at hr
          by_contra hr_gt
          push Not at hr_gt
          have hsub : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
              ({3, 4, 5, 6} : Finset (Fin 8)) := by
            intro i hi
            rw [Finset.mem_filter] at hi
            have hle8 : (r : ℝ) * (q / ((8 : ℕ) : ℝ)) ≤ 8 * h := by
              have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
              dsimp only [h]
              norm_num
              gcongr
            have hi_le : p_ex z i ≤ 8 * h := hi.2.trans hle8
            fin_cases i
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · rw [hp_ex_simp] at hi_le; linarith
            · simp
            · simp
            · simp
            · simp
            · rw [hp_ex_simp] at hi_le
              have hnot13 : ¬ stdNormalCDF z < 1 - 3 * h := not_lt_of_ge hU3
              simp [hnot13] at hi_le
              linarith
          by_cases hr4 : r = 4
          · subst hr4
            have hsub3 : Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((4 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) ⊆
                ({3, 4, 5} : Finset (Fin 8)) := by
              intro i hi
              have hmem := hsub hi
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · simp
              · rcases Finset.mem_insert.mp hmem with rfl | hmem
                · simp
                · rcases Finset.mem_insert.mp hmem with rfl | hmem
                  · simp
                  · have hi6 : i = 6 := by simpa using hmem
                    subst hi6
                    have h6le := (Finset.mem_filter.mp hi).2
                    rw [hp_ex_simp] at h6le
                    have hnot3 : ¬ stdNormalCDF z ≤ 3 * h := by linarith
                    simp [hnot3] at h6le
                    dsimp only [lam, h] at h6le
                    linarith
            have hle3 : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((4 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 3 :=
              (Finset.card_le_card hsub3).trans (by decide)
            omega
          · have hr5 : 5 ≤ r := by omega
            have hle4 : (Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ (r : ℝ) * (q / ((8 : ℕ) : ℝ)))).card ≤ 4 :=
              (Finset.card_le_card hsub).trans (by decide)
            omega
        · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          have hsub3 : ({3, 4, 5} : Finset (Fin 8)) ⊆
              Finset.univ.filter (fun i : Fin 8 => p_ex z i ≤ ((3 : ℕ) : ℝ) * (q / ((8 : ℕ) : ℝ))) := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            fin_cases i <;> simp at hi
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
            · rw [hp_ex_simp]; dsimp only [h] at *; linarith
          exact (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 8)).card).trans (Finset.card_le_card hsub3)
      dsimp only [bhFDP]
      rw [hR_eq]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      have hI0_eq : I₀Ex.filter (fun i => p_ex z i ≤ ((3 : ℕ) : ℝ) * q / ((8 : ℕ) : ℝ)) = {3, 4, 5} := by
        ext i
        rw [Finset.mem_filter]
        fin_cases i
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex, hp_ex_simp]; dsimp only [h] at *; linarith
        · simp [I₀Ex]
        · simp [I₀Ex]
      rw [hI0_eq, show ({3, 4, 5} : Finset (Fin 8)).card = 3 by decide]
      norm_num
    let g_lb : ℝ → ℝ :=
      S₁.indicator (fun _ => (1 : ℝ)) + S₂.indicator (fun _ => (3 / 5 : ℝ)) +
        S₃.indicator (fun _ => (3 / 5 : ℝ)) + S₄.indicator (fun _ => (1 : ℝ))
    have hg_int : Integrable g_lb (gaussianReal 0 1) :=
      (((integrable_const (1 : ℝ)).indicator hm_S₁).add
        ((integrable_const (3 / 5 : ℝ)).indicator hm_S₂)).add
        ((integrable_const (3 / 5 : ℝ)).indicator hm_S₃) |>.add
        ((integrable_const (1 : ℝ)).indicator hm_S₄)
    have hg_le : ∀ z : ℝ, g_lb z ≤ bhFDP 8 q I₀Ex (p_ex z) := by
      intro z
      have hd12 : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1]
      have hd13 : Disjoint S₁ S₃ := by
        rw [Set.disjoint_left]; intro y hy1 hy3; linarith [hy1.2, hy3.1]
      have hd14 : Disjoint S₁ S₄ := by
        rw [Set.disjoint_left]; intro y hy1 hy4; linarith [hy1.2, hy4.1]
      have hd23 : Disjoint S₂ S₃ := by
        rw [Set.disjoint_left]; intro y hy2 hy3; linarith [hy2.2, hy3.1]
      have hd24 : Disjoint S₂ S₄ := by
        rw [Set.disjoint_left]; intro y hy2 hy4; linarith [hy2.2, hy4.1]
      have hd34 : Disjoint S₃ S₄ := by
        rw [Set.disjoint_left]; intro y hy3 hy4; linarith [hy3.2, hy4.1]
      by_cases h1 : z ∈ S₁
      · have h2 : z ∉ S₂ := Set.disjoint_left.mp hd12 h1
        have h3 : z ∉ S₃ := Set.disjoint_left.mp hd13 h1
        have h4 : z ∉ S₄ := Set.disjoint_left.mp hd14 h1
        dsimp only [g_lb]
        simp only [Pi.add_apply, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, add_zero]
        exact (hval_S₁ z h1).ge
      · by_cases h2 : z ∈ S₂
        · have h3 : z ∉ S₃ := Set.disjoint_left.mp hd23 h2
          have h4 : z ∉ S₄ := Set.disjoint_left.mp hd24 h2
          dsimp only [g_lb]
          simp only [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, add_zero, zero_add]
          exact (hval_S₂ z h2).ge
        · by_cases h3 : z ∈ S₃
          · have h4 : z ∉ S₄ := Set.disjoint_left.mp hd34 h3
            dsimp only [g_lb]
            simp only [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_mem h3, Set.indicator_of_notMem h4, add_zero, zero_add]
            exact (hval_S₃ z h3).ge
          · by_cases h4 : z ∈ S₄
            · dsimp only [g_lb]
              simp only [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem h3, Set.indicator_of_mem h4, add_zero, zero_add]
              exact (hval_S₄ z h4).ge
            · dsimp only [g_lb]
              simp only [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, add_zero]
              exact hp_ex_nn z
    have hprob_S₁ : (gaussianReal 0 1).real S₁ = 3 * h := by
      have hset : S₁ = {z : ℝ | stdNormalCDF z ≤ 3 * h} := by
        ext z
        exact ⟨fun hz => hz.2, fun hz => ⟨stdNormalCDF_pos z, hz⟩⟩
      rw [hset]
      exact gaussianReal_prob_cdf_le (by positivity) (by linarith)
    have hprob_S₂ : (gaussianReal 0 1).real S₂ = 2 * h := by
      rw [show S₂ = {z : ℝ | 3 * h < stdNormalCDF z ∧ stdNormalCDF z ≤ 5 * h} from rfl,
        gaussianReal_prob_cdf_Ioc (by positivity) (by linarith) (by linarith)]
      ring
    have hprob_S₃ : (gaussianReal 0 1).real S₃ = 2 * h := by
      rw [show S₃ = {z : ℝ | 1 - 5 * h ≤ stdNormalCDF z ∧ stdNormalCDF z < 1 - 3 * h} from rfl,
        gaussianReal_prob_cdf_Ico (by linarith) (by linarith) (by linarith)]
      ring
    have hprob_S₄ : (gaussianReal 0 1).real S₄ = 3 * h := by
      have hm_lt : MeasurableSet {z : ℝ | stdNormalCDF z < 1 - 3 * h} :=
        stdNormalCDF_continuous.measurable measurableSet_Iio
      have hdiff : S₄ = Set.univ \ {z : ℝ | stdNormalCDF z < 1 - 3 * h} := by
        ext z
        simp only [S₄, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_sdiff, Set.mem_univ, true_and, not_lt]
        exact ⟨fun hz => hz.1, fun hz => ⟨hz, stdNormalCDF_lt_one z⟩⟩
      rw [hdiff, measureReal_sdiff (Set.subset_univ _) hm_lt,
        probReal_univ, gaussianReal_prob_cdf_lt (by linarith) (by linarith)]
      ring
    have hint_lb : ∫ z : ℝ, g_lb z ∂(gaussianReal 0 1) = (21 / 20 : ℝ) * q := by
      have hi1 : Integrable (S₁.indicator (fun _ => (1 : ℝ))) (gaussianReal 0 1) :=
        (integrable_const (1 : ℝ)).indicator hm_S₁
      have hi2 : Integrable (S₂.indicator (fun _ => (3 / 5 : ℝ))) (gaussianReal 0 1) :=
        (integrable_const (3 / 5 : ℝ)).indicator hm_S₂
      have hi3 : Integrable (S₃.indicator (fun _ => (3 / 5 : ℝ))) (gaussianReal 0 1) :=
        (integrable_const (3 / 5 : ℝ)).indicator hm_S₃
      have hi4 : Integrable (S₄.indicator (fun _ => (1 : ℝ))) (gaussianReal 0 1) :=
        (integrable_const (1 : ℝ)).indicator hm_S₄
      have h12 : Integrable (fun z : ℝ =>
          S₁.indicator (fun _ => (1 : ℝ)) z + S₂.indicator (fun _ => (3 / 5 : ℝ)) z)
          (gaussianReal 0 1) := hi1.add hi2
      have h123 : Integrable (fun z : ℝ =>
          (S₁.indicator (fun _ => (1 : ℝ)) z + S₂.indicator (fun _ => (3 / 5 : ℝ)) z) +
            S₃.indicator (fun _ => (3 / 5 : ℝ)) z) (gaussianReal 0 1) := h12.add hi3
      calc ∫ z : ℝ, g_lb z ∂(gaussianReal 0 1)
          = (∫ z : ℝ, ((S₁.indicator (fun _ => (1 : ℝ)) z +
                S₂.indicator (fun _ => (3 / 5 : ℝ)) z) +
                S₃.indicator (fun _ => (3 / 5 : ℝ)) z) ∂(gaussianReal 0 1)) +
              ∫ z : ℝ, S₄.indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) :=
            integral_add h123 hi4
        _ = ((∫ z : ℝ, (S₁.indicator (fun _ => (1 : ℝ)) z +
                S₂.indicator (fun _ => (3 / 5 : ℝ)) z) ∂(gaussianReal 0 1)) +
              ∫ z : ℝ, S₃.indicator (fun _ => (3 / 5 : ℝ)) z ∂(gaussianReal 0 1)) +
              ∫ z : ℝ, S₄.indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) := by
            rw [integral_add h12 hi3]
        _ = (((∫ z : ℝ, S₁.indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1)) +
                ∫ z : ℝ, S₂.indicator (fun _ => (3 / 5 : ℝ)) z ∂(gaussianReal 0 1)) +
              ∫ z : ℝ, S₃.indicator (fun _ => (3 / 5 : ℝ)) z ∂(gaussianReal 0 1)) +
              ∫ z : ℝ, S₄.indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) := by
            rw [integral_add hi1 hi2]
        _ = (21 / 20 : ℝ) * q := by
            rw [integral_indicator_const (1 : ℝ) hm_S₁,
              integral_indicator_const (3 / 5 : ℝ) hm_S₂,
              integral_indicator_const (3 / 5 : ℝ) hm_S₃,
              integral_indicator_const (1 : ℝ) hm_S₄,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              hprob_S₁, hprob_S₂, hprob_S₃, hprob_S₄]
            dsimp only [h]
            ring
    calc (21 / 20 : ℝ) * q = ∫ z : ℝ, g_lb z ∂(gaussianReal 0 1) := hint_lb.symm
      _ ≤ ∫ z : ℝ, bhFDP 8 q I₀Ex (p_ex z) ∂(gaussianReal 0 1) :=
          integral_mono hg_int hp_ex_int hg_le

private lemma fdr_eight_example_ge :
    let q : ℝ := stdNormalCDF (-160)
    let I₀ : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
    let h : ℝ := q / 8
    let lam : ℝ := 9 * h / 2
    let a : Fin 8 → ℝ → ℝ := fun i x =>
      if i = 6 then (if 1 - 3 * h ≤ stdNormalCDF x then 1 else lam)
      else if i = 7 then (if stdNormalCDF x < 1 - 3 * h then lam else 1)
      else 0
    I₀.Nonempty ∧
      (∀ i : Fin 8, Measurable (a i) ∧ Monotone (a i) ∧ ∀ x, a i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (21 / 20 : ℝ) * q ≤ bhFDR 8 q SEx I₀ a := by
  have hq_pos : 0 < stdNormalCDF (-160) := stdNormalCDF_pos (-160)
  have hq_lt_half : stdNormalCDF (-160) < 1 / 2 := by
    rw [← stdNormalCDF_zero]
    exact stdNormalCDF_strictMono (by norm_num)
  exact fdr_eight_lower_of_params (stdNormalCDF (-160)) hq_pos hq_lt_half

end CounterexampleLowerBound

end OMA.P_arxiv_2611_19589

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_19589.main) := by
  intro hmain
  let q : ℝ := OMA.S_arxiv_2611_19589.stdNormalCDF (-160)
  have hq_pos : 0 < q := OMA.P_arxiv_2611_19589.stdNormalCDF_pos (-160)
  have hq_lt1 : q < 1 := by
    have : q < 1 / 2 := by
      dsimp only [q]
      rw [← OMA.P_arxiv_2611_19589.stdNormalCDF_zero]
      exact OMA.P_arxiv_2611_19589.stdNormalCDF_strictMono (by norm_num)
    linarith
  let I₀ : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  let h : ℝ := q / 8
  let lam : ℝ := 9 * h / 2
  let a : Fin 8 → ℝ → ℝ := fun i x =>
    if i = 6 then (if 1 - 3 * h ≤ OMA.S_arxiv_2611_19589.stdNormalCDF x then 1 else lam)
    else if i = 7 then (if OMA.S_arxiv_2611_19589.stdNormalCDF x < 1 - 3 * h then lam else 1)
    else 0
  obtain ⟨hI0, ha, hfdr⟩ := OMA.P_arxiv_2611_19589.fdr_eight_example_ge
  have h_le_sup := hmain 8 q (by norm_num) hq_pos hq_lt1
    OMA.P_arxiv_2611_19589.SEx I₀ a OMA.P_arxiv_2611_19589.isCorrMatrix_SEx hI0 ha
  have hsimes_le : ∀ p ∈ {p : ℝ | ∃ S' : Matrix (Fin 8) (Fin 8) ℝ,
      OMA.S_arxiv_2611_19589.IsCorrMatrix S' ∧ p = OMA.S_arxiv_2611_19589.simesProb 8 q S'},
      p ≤ (41 / 40 : ℝ) * q := by
    rintro p ⟨S', hS', rfl⟩
    exact OMA.P_arxiv_2611_19589.simesProb_eight_le hS'
  have hne : ({p : ℝ | ∃ S' : Matrix (Fin 8) (Fin 8) ℝ,
      OMA.S_arxiv_2611_19589.IsCorrMatrix S' ∧
      p = OMA.S_arxiv_2611_19589.simesProb 8 q S'}).Nonempty :=
    ⟨_, OMA.P_arxiv_2611_19589.SEx, OMA.P_arxiv_2611_19589.isCorrMatrix_SEx, rfl⟩
  have hsup_le : sSup {p : ℝ | ∃ S' : Matrix (Fin 8) (Fin 8) ℝ,
      OMA.S_arxiv_2611_19589.IsCorrMatrix S' ∧ p = OMA.S_arxiv_2611_19589.simesProb 8 q S'} ≤
      (41 / 40 : ℝ) * q :=
    csSup_le hne hsimes_le
  linarith
