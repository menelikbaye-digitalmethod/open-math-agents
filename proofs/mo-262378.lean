import OMAStatements.S_mo_262378
import Mathlib

open OMA.S_mo_262378
open MeasureTheory
open scoped ENNReal Topology

private noncomputable def testBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def testU (x : ℝ) : ℂ :=
  (testBump x : ℂ)

private lemma testU_contDiff : ContDiff ℝ (⊤ : ℕ∞) testU :=
  Complex.ofRealCLM.contDiff.comp testBump.contDiff

private lemma testU_hasCompactSupport : HasCompactSupport testU :=
  testBump.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma testU_zero_of_one_le {y : ℝ} (hy : 1 ≤ |y|) : testU y = 0 := by
  have h : testBump y = 0 := testBump.zero_of_le_dist (by simpa [testBump, Real.dist_eq] using hy)
  simp [testU, h]

private lemma hilbertTransform_testU_eq {x : ℝ} (hx : 2 < x) :
    hilbertTransform testU x =
      (-Complex.I) * ((∫ y : ℝ, testBump y / (Real.pi * (x - y)) : ℝ) : ℂ) := by
  have hconst :
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∫ y in {y : ℝ | ε < |x - y|}, testU y / (Complex.I * Real.pi * (x - y))) =
          ∫ y : ℝ, testU y / (Complex.I * Real.pi * (x - y)) := by
    intro ε hε
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp only [Set.mem_ofPred_eq, not_lt] at hy
    have hy1 : 1 ≤ |y| := by
      have htri : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
      have hax : |x| = x := abs_of_pos (by linarith)
      linarith [hε.2]
    simp [testU_zero_of_one_le hy1]
  have htend :
      Filter.Tendsto
        (fun ε : ℝ => ∫ y in {y : ℝ | ε < |x - y|}, testU y / (Complex.I * Real.pi * (x - y)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y : ℝ, testU y / (Complex.I * Real.pi * (x - y)))) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, by norm_num, fun _ h => h⟩] with ε hε
    exact (hconst ε hε).symm
  rw [hilbertTransform, htend.limUnder_eq]
  have hrew :
      (fun y : ℝ => testU y / (Complex.I * Real.pi * (x - y))) =
        fun y : ℝ => (-Complex.I) * ((testBump y / (Real.pi * (x - y)) : ℝ) : ℂ) := by
    ext y
    simp only [testU, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_ofReal

private lemma testBump_integral_ge_one : 1 ≤ ∫ y : ℝ, testBump y := by
  have hint : Integrable (fun y : ℝ => testBump y) volume :=
    testBump.continuous.integrable_of_hasCompactSupport testBump.hasCompactSupport
  have hset :
      ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) ≤ ∫ y : ℝ, testBump y := by
    calc
      ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ)
        = ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), testBump y := by
            refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
            refine (testBump.one_of_mem_closedBall ?_).symm
            simpa [testBump, Real.dist_eq, abs_le] using hy
      _ ≤ ∫ y : ℝ, testBump y := by
            refine setIntegral_le_integral hint ?_
            exact Filter.Eventually.of_forall fun y => testBump.nonneg
  have hval : ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) = 1 := by
    simp [Measure.real]
    norm_num
  linarith

private lemma hilbertTransform_testU_norm_ge {x : ℝ} (hx : 2 < x) :
    (2 * Real.pi)⁻¹ * x⁻¹ ≤ ‖hilbertTransform testU x‖ := by
  rw [hilbertTransform_testU_eq hx, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
  have hcont_denom : ContinuousOn (fun y : ℝ => testBump y / (Real.pi * (x - y))) (Metric.closedBall 0 1) := by
    refine ContinuousOn.div testBump.continuous.continuousOn ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    · intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
      have hxy : 0 < x - y := by linarith [(abs_le.mp hy).2]
      exact mul_ne_zero Real.pi_ne_zero hxy.ne'
  have hint1 : Integrable (fun y : ℝ => testBump y / (Real.pi * (x + 1))) volume :=
    (testBump.continuous.integrable_of_hasCompactSupport testBump.hasCompactSupport).div_const _
  have hint2 : Integrable (fun y : ℝ => testBump y / (Real.pi * (x - y))) volume := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 1)]
    · exact hcont_denom.integrableOn_compact (isCompact_closedBall 0 1)
    · intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      by_contra! hlt
      have hz : testBump y = 0 := testBump.zero_of_le_dist (by simpa [testBump, Real.dist_eq] using hlt.le)
      simp [hz] at hy
  have hmono :
      ∫ y : ℝ, testBump y / (Real.pi * (x + 1)) ≤ ∫ y : ℝ, testBump y / (Real.pi * (x - y)) := by
    refine integral_mono hint1 hint2 fun y => ?_
    by_cases hy : |y| ≤ 1
    · have hy_ge : -1 ≤ y := (abs_le.mp hy).1
      have hy_le : y ≤ 1 := (abs_le.mp hy).2
      have hxy : 0 < x - y := by linarith
      refine div_le_div_of_nonneg_left testBump.nonneg (mul_pos Real.pi_pos hxy) ?_
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    · have hz : testBump y = 0 := testBump.zero_of_le_dist (by simpa [testBump, Real.dist_eq] using (not_le.mp hy).le)
      simp [hz]
  have hint_const :
      ∫ y : ℝ, testBump y / (Real.pi * (x + 1)) = (∫ y : ℝ, testBump y) / (Real.pi * (x + 1)) := by
    simp_rw [div_eq_mul_inv]
    exact integral_mul_const _ _
  have hpos_int : 1 / (Real.pi * (x + 1)) ≤ ∫ y : ℝ, testBump y / (Real.pi * (x - y)) := by
    calc
      1 / (Real.pi * (x + 1))
        ≤ (∫ y : ℝ, testBump y) / (Real.pi * (x + 1)) :=
          div_le_div_of_nonneg_right testBump_integral_ge_one (mul_pos Real.pi_pos (by linarith)).le
      _ = ∫ y : ℝ, testBump y / (Real.pi * (x + 1)) := hint_const.symm
      _ ≤ ∫ y : ℝ, testBump y / (Real.pi * (x - y)) := hmono
  have h1 : (2 * Real.pi)⁻¹ * x⁻¹ ≤ 1 / (Real.pi * (x + 1)) := by
    rw [one_div, ← mul_inv]
    refine inv_anti₀ (mul_pos Real.pi_pos (by linarith)) ?_
    have : x + 1 ≤ 2 * x := by linarith
    calc
      Real.pi * (x + 1) ≤ Real.pi * (2 * x) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
      _ = 2 * Real.pi * x := by ring
  have hnonneg : 0 ≤ ∫ y : ℝ, testBump y / (Real.pi * (x - y)) :=
    le_trans (div_nonneg zero_le_one (mul_pos Real.pi_pos (by linarith)).le) hpos_int
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact le_trans h1 hpos_int

theorem OMA.solution : type_of% @OMA.S_mo_262378.main := by
  rintro ⟨p, q, C, hp0, hp1, hq0, hq1, hC, hbound⟩
  have hmem : MemLp testU p volume :=
    (Complex.continuous_ofReal.comp testBump.continuous).memLp_of_hasCompactSupport testU_hasCompactSupport
  have hboundU : eLpNorm (hilbertTransform testU) q volume ≤ C * eLpNorm testU p volume :=
    hbound testU testU_contDiff testU_hasCompactSupport
  have hlt : eLpNorm (hilbertTransform testU) q volume < ⊤ :=
    lt_of_le_of_lt hboundU (ENNReal.mul_lt_top hC hmem.eLpNorm_lt_top)
  have hlint : ∫⁻ x : ℝ, ‖hilbertTransform testU x‖ₑ ^ q.toReal ∂volume < ⊤ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0.ne' hq1.ne_top hlt
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq1.ne_top
  have hq_lt : q.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono (by norm_num) hq1
  have hset_lint : ∫⁻ x in Set.Ioi (2 : ℝ), ‖hilbertTransform testU x‖ₑ ^ q.toReal ∂volume < ⊤ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hlint
  have hconst_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ ^ q.toReal :=
    Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)) _
  have hrpow_lint :
      ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (x ^ (-q.toReal)) ∂volume < ⊤ := by
    have hle :
        ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ q.toReal) * ENNReal.ofReal (x ^ (-q.toReal)) ∂volume ≤
          ∫⁻ x in Set.Ioi (2 : ℝ), ‖hilbertTransform testU x‖ₑ ^ q.toReal ∂volume := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun x hx => ?_)
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hnorm : (2 * Real.pi)⁻¹ * x⁻¹ ≤ ‖hilbertTransform testU x‖ :=
        hilbertTransform_testU_norm_ge hx
      have h1 :
          ((2 * Real.pi)⁻¹ * x⁻¹) ^ q.toReal ≤ ‖hilbertTransform testU x‖ ^ q.toReal :=
        Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) (inv_nonneg.mpr hx_pos.le))
          hnorm hq_pos.le
      rw [Real.mul_rpow (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) (inv_nonneg.mpr hx_pos.le),
        ← Real.rpow_neg_one x, ← Real.rpow_mul hx_pos.le, neg_one_mul] at h1
      calc
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ q.toReal) * ENNReal.ofReal (x ^ (-q.toReal))
          = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ q.toReal * x ^ (-q.toReal)) := by
              rw [ENNReal.ofReal_mul hconst_pos.le]
        _ ≤ ENNReal.ofReal (‖hilbertTransform testU x‖ ^ q.toReal) := ENNReal.ofReal_le_ofReal h1
        _ = ‖hilbertTransform testU x‖ₑ ^ q.toReal := by
              rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    rw [lintegral_const_mul _ (by fun_prop)] at hle
    have hmul_lt : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ q.toReal) * ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (x ^ (-q.toReal)) ∂volume < ⊤ :=
      lt_of_le_of_lt hle hset_lint
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hconst_pos).ne'
    · simp [h0]
  have hint_rpow : IntegrableOn (fun x : ℝ => x ^ (-q.toReal)) (Set.Ioi 2) volume := by
    refine ⟨?_, ?_⟩
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      have hcongr :
          ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal ‖x ^ (-q.toReal)‖ ∂volume =
            ∫⁻ x in Set.Ioi (2 : ℝ), ENNReal.ofReal (x ^ (-q.toReal)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      rw [hcongr]
      exact hrpow_lint
  have hlt_neg_one : -q.toReal < -1 :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hint_rpow
  linarith
