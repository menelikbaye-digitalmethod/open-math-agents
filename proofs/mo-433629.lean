import OMAStatements.S_mo_433629
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.S_mo_433629_Proof

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (s : Set α) : ρ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma mollified_integral_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b) (hν : ∀ᵐ y ∂ν, y ∈ Icc a b)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    |(∫ y, (h⁻¹ * ∫ s in y..(y + h), φ s) ∂ν) -
      (∫ y, (h⁻¹ * ∫ s in y..(y + h), φ s) ∂μ)| ≤
      ∫ x in Icc a b, |ν.real (Iic x) - μ.real (Iic x)| := by
  let g : ℝ → ℝ := fun y ↦ h⁻¹ * ∫ s in y..(y + h), φ s
  let g' : ℝ → ℝ := fun x ↦ h⁻¹ * (φ (x + h) - φ x)
  have hφ_cont : Continuous φ := hφ.continuous
  have hg'_cont : Continuous g' :=
    continuous_const.mul ((hφ_cont.comp (continuous_id.add continuous_const)).sub hφ_cont)
  have hg'_bound : ∀ x, |g' x| ≤ 1 := by
    intro x
    have hlip : |φ (x + h) - φ x| ≤ h := by
      have h1 := hφ.dist_le_mul (x + h) x
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
      simpa [add_sub_cancel_left, abs_of_pos hh] using h1
    rw [show g' x = h⁻¹ * (φ (x + h) - φ x) from rfl, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * |φ (x + h) - φ x| ≤ h⁻¹ * h := by gcongr
      _ = 1 := inv_mul_cancel₀ hh.ne'
  have hderiv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have hF1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) (φ (x + h)) (x + h) :=
      intervalIntegral.integral_hasDerivAt_right
        (hφ_cont.intervalIntegrable 0 (x + h))
        hφ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hφ_cont.continuousAt
    have hF1' : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..(u + h), φ s) (φ (x + h)) x := by
      simpa [Function.comp_def] using hF1.comp x ((hasDerivAt_id x).add_const h)
    have hF2 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) (φ x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hφ_cont.intervalIntegrable 0 x)
        hφ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hφ_cont.continuousAt
    have hsub := (hF1'.sub hF2).const_mul h⁻¹
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simp only [g, Pi.sub_apply]
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) 0 u)
      (hφ_cont.intervalIntegrable (μ := volume) u (u + h))
    linarith
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hg_eq : ∀ y ∈ Icc a b, g y - g a = ∫ x in Icc a b, (Iio y).indicator g' x := by
    intro y hy
    have hftc : ∫ x in a..y, g' x = g y - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (hg'_cont.intervalIntegrable a y)
    rw [← hftc, intervalIntegral.integral_of_le hy.1, setIntegral_indicator measurableSet_Iio]
    have h_set : Icc a b ∩ Iio y = Ico a y := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le.trans hy.2⟩, h3⟩⟩
    rw [h_set, setIntegral_congr_set Ico_ae_eq_Ioc]
  have hfubini : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ y ∂ρ, y ∈ Icc a b) →
      (∫ y, g y ∂ρ) - g a = ∫ x in Icc a b, (1 - ρ.real (Iic x)) * g' x := by
    intro ρ _ hρ
    have hg_int : Integrable g ρ := by
      have hbdd : ∀ᵐ y ∂ρ, ‖g y‖ ≤ sSup (Set.image (fun z ↦ ‖g z‖) (Icc a b)) := by
        filter_upwards [hρ] with y hy
        exact le_csSup (isCompact_Icc.image (continuous_norm.comp hg_cont)).bddAbove
          ⟨y, hy, rfl⟩
      exact Integrable.of_bound hg_cont.aestronglyMeasurable _ hbdd
    have hsub_int : (∫ y, g y ∂ρ) - g a = ∫ y, (g y - g a) ∂ρ := by
      rw [integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub_int]
    have hcongr : ∫ y, (g y - g a) ∂ρ = ∫ y, (∫ x in Icc a b, (Iio y).indicator g' x) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hρ] with y hy using hg_eq y hy
    rw [hcongr]
    let K : ℝ → ℝ → ℝ := fun y x ↦ if x < y then g' x else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      refine Measurable.ite ?_ (hg'_cont.measurable.comp measurable_snd) measurable_const
      exact measurableSet_lt measurable_snd measurable_fst
    have hK_int : Integrable (Function.uncurry K) (ρ.prod (volume.restrict (Icc a b))) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
      simp only [Function.uncurry, K, Real.norm_eq_abs]
      split_ifs
      · exact hg'_bound p.2
      · simp
    have hswap := MeasureTheory.integral_integral_swap hK_int
    have hlhs : (∫ y, (∫ x in Icc a b, (Iio y).indicator g' x) ∂ρ) =
        ∫ y, (∫ x in Icc a b, K y x) ∂ρ := rfl
    rw [hlhs, hswap]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    have hinner : (fun y ↦ K y x) = (Ioi x).indicator (fun _ ↦ g' x) := by
      ext y; simp [K, Set.indicator, mem_Ioi]
    rw [hinner, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
    have hcompl : (Ioi x : Set ℝ) = (Iic x)ᶜ := by ext y; simp
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [show (∫ y, g y ∂ν) - (∫ y, g y ∂μ) = ((∫ y, g y ∂ν) - g a) - ((∫ y, g y ∂μ) - g a) by ring]
  rw [hfubini ν hν, hfubini μ hμ]
  have hint_prod : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      IntegrableOn (fun x ↦ (1 - ρ.real (Iic x)) * g' x) (Icc a b) volume := by
    intro ρ _
    have hm : Measurable (fun x ↦ (1 - ρ.real (Iic x)) * g' x) := by
      have hmono : Monotone (fun x ↦ ρ.real (Iic x)) := fun x y hxy ↦
        measureReal_mono (Iic_subset_Iic.mpr hxy)
      exact (measurable_const.sub hmono.measurable).mul hg'_cont.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : 0 ≤ ρ.real (Iic x) := measureReal_nonneg
    have h2 : ρ.real (Iic x) ≤ 1 := measureReal_le_one_of_prob ρ (Iic x)
    have h3 : |1 - ρ.real (Iic x)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |1 - ρ.real (Iic x)| * |g' x| ≤ 1 * 1 := mul_le_mul h3 (hg'_bound x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [← integral_sub (hint_prod ν) (hint_prod μ)]
  have hsub_eq : ∀ x, (1 - ν.real (Iic x)) * g' x - (1 - μ.real (Iic x)) * g' x =
      (μ.real (Iic x) - ν.real (Iic x)) * g' x := fun x ↦ by ring
  simp_rw [hsub_eq]
  calc |∫ x in Icc a b, (μ.real (Iic x) - ν.real (Iic x)) * g' x|
      ≤ ∫ x in Icc a b, |(μ.real (Iic x) - ν.real (Iic x)) * g' x| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Icc a b))
            (fun x ↦ (μ.real (Iic x) - ν.real (Iic x)) * g' x)
    _ ≤ ∫ x in Icc a b, |ν.real (Iic x) - μ.real (Iic x)| := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x _ ↦ ?_
        · exact ((hint_prod ν).sub (hint_prod μ)).norm.congr (ae_of_all _ fun x ↦ by simp [hsub_eq])
        · have hm : Measurable (fun x ↦ |ν.real (Iic x) - μ.real (Iic x)|) :=
            ((Monotone.measurable (fun x y hxy ↦ measureReal_mono (Iic_subset_Iic.mpr hxy))).sub
              (Monotone.measurable (fun x y hxy ↦ measureReal_mono (Iic_subset_Iic.mpr hxy)))).abs
          refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs]
          have h1 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
          have h2 : ν.real (Iic x) ≤ 1 := measureReal_le_one_of_prob ν (Iic x)
          have h3 : 0 ≤ μ.real (Iic x) := measureReal_nonneg
          have h4 : μ.real (Iic x) ≤ 1 := measureReal_le_one_of_prob μ (Iic x)
          rw [abs_le]; constructor <;> linarith
        · rw [abs_mul, abs_sub_comm]
          calc |ν.real (Iic x) - μ.real (Iic x)| * |g' x|
              ≤ |ν.real (Iic x) - μ.real (Iic x)| * 1 := by gcongr; exact hg'_bound x
            _ = |ν.real (Iic x) - μ.real (Iic x)| := mul_one _

private lemma w1_le_integral_abs_sub_cdf
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a < b)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b) (hν : ∀ᵐ y ∂ν, y ∈ Icc a b) :
    OMA.S_mo_433629.w1 ν μ ≤ ∫ x in Icc a b, |ν.real (Iic x) - μ.real (Iic x)| := by
  unfold OMA.S_mo_433629.w1
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro z ⟨φ, hφ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let h : ℝ := ε / 2
  have hh : 0 < h := half_pos hε
  let g : ℝ → ℝ := fun y ↦ h⁻¹ * ∫ s in y..(y + h), φ s
  have hφ_cont : Continuous φ := hφ.continuous
  have happrox : ∀ y, |φ y - g y| ≤ h := by
    intro y
    have hsub : φ y - g y = h⁻¹ * ∫ s in y..(y + h), (φ y - φ s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hφ_cont.intervalIntegrable y (y + h))]
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, g]
      field_simp [hh.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hint_le : |∫ s in y..(y + h), (φ y - φ s)| ≤ h * |y + h - y| := by
      have hbound : ∀ s ∈ Set.uIoc y (y + h), ‖φ y - φ s‖ ≤ h := by
        intro s hs
        rw [Set.uIoc_of_le (by linarith)] at hs
        have h1 := hφ.dist_le_mul y s
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
        rw [Real.norm_eq_abs]
        calc |φ y - φ s| ≤ |y - s| := h1
          _ ≤ h := by rw [abs_sub_comm, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [add_sub_cancel_left, abs_of_pos hh] at hint_le
    calc h⁻¹ * |∫ s in y..(y + h), (φ y - φ s)| ≤ h⁻¹ * (h * h) := by gcongr
      _ = h := by field_simp [hh.ne']
  have hint_diff : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ y ∂ρ, y ∈ Icc a b) →
      |(∫ y, φ y ∂ρ) - (∫ y, g y ∂ρ)| ≤ h := by
    intro ρ _ hρ
    have hφ_int : Integrable φ ρ := by
      have hbdd : ∀ᵐ y ∂ρ, ‖φ y‖ ≤ sSup (Set.image (fun z ↦ ‖φ z‖) (Icc a b)) := by
        filter_upwards [hρ] with y hy
        exact le_csSup (isCompact_Icc.image (continuous_norm.comp hφ_cont)).bddAbove
          ⟨y, hy, rfl⟩
      exact Integrable.of_bound hφ_cont.aestronglyMeasurable _ hbdd
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun u ↦ ∫ s in (0 : ℝ)..u, φ s) :=
        intervalIntegral.continuous_primitive (fun x y ↦ hφ_cont.intervalIntegrable x y) 0
      have heq : g = fun y ↦ h⁻¹ * ((∫ s in (0 : ℝ)..(y + h), φ s) - ∫ s in (0 : ℝ)..y, φ s) := by
        ext y; simp only [g]; congr 1
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (μ := volume) 0 y)
          (hφ_cont.intervalIntegrable (μ := volume) y (y + h))
        linarith
      rw [heq]
      exact continuous_const.mul ((h1.comp (continuous_id.add continuous_const)).sub h1)
    have hg_int : Integrable g ρ := by
      have hbdd : ∀ᵐ y ∂ρ, ‖g y‖ ≤ sSup (Set.image (fun z ↦ ‖g z‖) (Icc a b)) := by
        filter_upwards [hρ] with y hy
        exact le_csSup (isCompact_Icc.image (continuous_norm.comp hg_cont)).bddAbove
          ⟨y, hy, rfl⟩
      exact Integrable.of_bound hg_cont.aestronglyMeasurable _ hbdd
    rw [← integral_sub hφ_int hg_int]
    calc |∫ y, (φ y - g y) ∂ρ| ≤ ∫ y, |φ y - g y| ∂ρ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := ρ) (fun y ↦ φ y - g y)
      _ ≤ ∫ _y, h ∂ρ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const h) (ae_of_all _ happrox)
      _ = h := by rw [integral_const, probReal_univ, one_smul]
  have h1 := hint_diff ν hν
  have h2 := hint_diff μ hμ
  have h3 : |(∫ y, g y ∂ν) - (∫ y, g y ∂μ)| ≤
      ∫ x in Icc a b, |ν.real (Iic x) - μ.real (Iic x)| :=
    mollified_integral_sub μ ν hab hh hμ hν φ hφ
  have htri : |(∫ y, φ y ∂ν) - (∫ y, φ y ∂μ)| ≤
      |(∫ y, φ y ∂ν) - (∫ y, g y ∂ν)| + |(∫ y, g y ∂ν) - (∫ y, g y ∂μ)| +
      |(∫ y, φ y ∂μ) - (∫ y, g y ∂μ)| := by
    linarith [abs_sub_le (∫ y, φ y ∂ν) (∫ y, g y ∂ν) (∫ y, φ y ∂μ),
              abs_sub_le (∫ y, g y ∂ν) (∫ y, g y ∂μ) (∫ y, φ y ∂μ),
              abs_sub_comm (∫ y, g y ∂μ) (∫ y, φ y ∂μ)]
  dsimp only [h] at h1 h2
  linarith

private lemma measurable_kernel_real_Iic
    {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsMarkovKernel κ] :
    Measurable (fun p : Ω × ℝ ↦ (κ p.1).real (Iic p.2)) := by
  let approx : ℕ → Ω × ℝ → ℝ := fun m p ↦
    (κ p.1).real (Iic (((⌈((m + 1 : ℕ) : ℝ) * p.2⌉ : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
  have hmeas : ∀ m, Measurable (approx m) := by
    intro m
    let f : Ω × ℤ → ℝ := fun q ↦ (κ q.1).real (Iic ((q.2 : ℝ) / ((m + 1 : ℕ) : ℝ)))
    have hf : Measurable f := by
      refine measurable_from_prod_countable_left fun k ↦ ?_
      dsimp only [f]
      exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ measurableSet_Iic)
    have hg : Measurable (fun p : Ω × ℝ ↦ (p.1, (⌈((m + 1 : ℕ) : ℝ) * p.2⌉ : ℤ))) := by
      refine Measurable.prodMk measurable_fst ?_
      have hmono : Monotone (fun x : ℝ ↦ (⌈((m + 1 : ℕ) : ℝ) * x⌉ : ℤ)) :=
        fun x y hxy ↦ Int.ceil_mono (by gcongr)
      exact hmono.measurable.comp measurable_snd
    exact hf.comp hg
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hrc : Tendsto (fun x ↦ (κ p.1).real (Iic x)) (𝓝[≥] p.2) (𝓝 ((κ p.1).real (Iic p.2))) := by
    have heq : (fun x ↦ (κ p.1).real (Iic x)) = ⇑(cdf (κ p.1)) := by
      ext x; exact (cdf_eq_real (κ p.1) x).symm
    rw [heq]
    simpa only [ContinuousWithinAt, cdf_eq_real] using (cdf (κ p.1)).right_continuous p.2
  refine hrc.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun m ↦ ?_)
  · have h_lb : ∀ m : ℕ, p.2 ≤ ((⌈((m + 1 : ℕ) : ℝ) * p.2⌉ : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      intro m
      have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [le_div_iff₀ hm, mul_comm]
      exact Int.le_ceil _
    have h_ub : ∀ m : ℕ, ((⌈((m + 1 : ℕ) : ℝ) * p.2⌉ : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        p.2 + 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [div_le_iff₀ hm, add_mul, one_div_mul_cancel hm.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h_lb h_ub
    simpa [one_div] using
      (tendsto_const_nhds (x := p.2)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · show p.2 ≤ ((⌈((m + 1 : ℕ) : ℝ) * p.2⌉ : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [le_div_iff₀ hm, mul_comm]
    exact Int.le_ceil _

private lemma integral_kernel_real_Iic
    {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω) [IsProbabilityMeasure p]
    (κ : Kernel Ω ℝ) [IsMarkovKernel κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hbind : p.bind κ = ν) (x : ℝ) :
    ∫ z, (κ z).real (Iic x) ∂p = ν.real (Iic x) := by
  have h1 : ν (Iic x) = ∫⁻ z, κ z (Iic x) ∂p := by
    rw [← hbind, Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable κ)]
  have h2 : ∫ z, (κ z).real (Iic x) ∂p = (∫⁻ z, κ z (Iic x) ∂p).toReal := by
    refine integral_toReal (Kernel.measurable_coe κ measurableSet_Iic).aemeasurable ?_
    exact ae_of_all _ fun z ↦ measure_lt_top (κ z) (Iic x)
  rw [h2, ← h1]
  rfl

end OMA.S_mo_433629_Proof

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_433629_Proof

theorem OMA.solution : type_of% @OMA.S_mo_433629.main := by
  intro Ω _ n p _ κ _ ν _ a b t hn hab ht hbind hsupp
  let P : Measure (Fin n → Ω) := Measure.pi p
  have : IsProbabilityMeasure P := inferInstance
  -- Step 1: ν is supported on Icc a b
  let i0 : Fin n := ⟨0, hn⟩
  have hν_supp : ∀ᵐ x ∂ν, x ∈ Icc a b := by
    rw [ae_iff]
    have hcompl : (Icc a b)ᶜ = {x | ¬ x ∈ Icc a b} := rfl
    rw [← hcompl, ← hbind i0, Measure.bind_apply measurableSet_Icc.compl (Kernel.aemeasurable (κ i0))]
    have hzero : ∀ᵐ z ∂p i0, κ i0 z (Icc a b)ᶜ = 0 := by
      filter_upwards [hsupp i0] with z hz
      exact ae_iff.mp hz
    rw [lintegral_congr_ae hzero, lintegral_zero]
  -- Step 2: empirical κ w is always a probability measure, and a.e. supported on Icc a b
  have hemp_prob : ∀ w, IsProbabilityMeasure (OMA.S_mo_433629.empirical κ w) := by
    intro w
    constructor
    simp only [OMA.S_mo_433629.empirical, Measure.smul_apply, smul_eq_mul,
      Measure.coe_finsetSum, Finset.sum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top n)
  have hemp_supp : ∀ᵐ w ∂P, ∀ᵐ x ∂OMA.S_mo_433629.empirical κ w, x ∈ Icc a b := by
    have hall : ∀ i, ∀ᵐ w ∂P, ∀ᵐ x ∂κ i (w i), x ∈ Icc a b := fun i ↦
      (MeasureTheory.measurePreserving_eval p i).quasiMeasurePreserving.ae (hsupp i)
    filter_upwards [ae_all_iff.mpr hall] with w hw
    rw [ae_iff]
    have hcompl : (Icc a b)ᶜ = {x | ¬ x ∈ Icc a b} := rfl
    rw [← hcompl]
    simp only [OMA.S_mo_433629.empirical, Measure.smul_apply, smul_eq_mul,
      Measure.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ i, κ i (w i) (Icc a b)ᶜ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ae_iff.mp (hw i)
    rw [hsum, mul_zero]
  -- Step 3: Normalized Lebesgue measure on Icc a b
  have hba : 0 < b - a := sub_pos.mpr hab
  let μ_ab : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)
  have : IsProbabilityMeasure μ_ab := by
    constructor
    simp only [μ_ab, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top
  -- Step 4: Define Xbar and Z
  let X : (i : Fin n) → Ω → ℝ → ℝ := fun i z x ↦ (κ i z).real (Iic x) - ν.real (Iic x)
  let Xbar : (Fin n → Ω) → ℝ → ℝ := fun w x ↦ (n : ℝ)⁻¹ * ∑ i, X i (w i) x
  let Z : (Fin n → Ω) → ℝ := fun w ↦ ∫ x, |Xbar w x| ∂μ_ab
  have hemp_real_Iic : ∀ w x, (OMA.S_mo_433629.empirical κ w).real (Iic x) =
      (n : ℝ)⁻¹ * ∑ i, (κ i (w i)).real (Iic x) := by
    intro w x
    simp only [Measure.real, OMA.S_mo_433629.empirical, Measure.smul_apply, smul_eq_mul,
      Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    congr 1
    exact ENNReal.toReal_sum fun i _ ↦ measure_ne_top (κ i (w i)) (Iic x)
  have hXbar_eq : ∀ w x, |ν.real (Iic x) - (OMA.S_mo_433629.empirical κ w).real (Iic x)| =
      |Xbar w x| := by
    intro w x
    rw [abs_sub_comm, hemp_real_Iic]
    congr 1
    simp only [Xbar, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  have hw1_le : ∀ᵐ w ∂P, OMA.S_mo_433629.w1 ν (OMA.S_mo_433629.empirical κ w) ≤ (b - a) * Z w := by
    filter_upwards [hemp_supp] with w hw
    have := hemp_prob w
    calc OMA.S_mo_433629.w1 ν (OMA.S_mo_433629.empirical κ w)
        ≤ ∫ x in Icc a b, |ν.real (Iic x) - (OMA.S_mo_433629.empirical κ w).real (Iic x)| :=
          w1_le_integral_abs_sub_cdf (OMA.S_mo_433629.empirical κ w) ν hab hw hν_supp
      _ = ∫ x in Icc a b, |Xbar w x| := by simp_rw [hXbar_eq]
      _ = (b - a) * Z w := by
          simp only [Z, μ_ab, integral_smul_measure, ENNReal.toReal_inv,
            ENNReal.toReal_ofReal hba.le, smul_eq_mul]
          field_simp [hba.ne']
  -- Step 5: Joint measurability and boundedness of Xbar
  have hXbar_meas : Measurable (Function.uncurry Xbar) := by
    have hν_meas : Measurable (fun x ↦ ν.real (Iic x)) :=
      Monotone.measurable fun x y hxy ↦ measureReal_mono (Iic_subset_Iic.mpr hxy)
    have hterm : ∀ i : Fin n, Measurable (fun q : (Fin n → Ω) × ℝ ↦ X i (q.1 i) q.2) := by
      intro i
      refine Measurable.sub ?_ (hν_meas.comp measurable_snd)
      change Measurable ((fun p : Ω × ℝ ↦ (κ i p.1).real (Iic p.2)) ∘
        fun q : (Fin n → Ω) × ℝ ↦ (q.1 i, q.2))
      exact (measurable_kernel_real_Iic (κ i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hterm i)
  have hXbar_bound : ∀ w x, |Xbar w x| ≤ 1 := by
    intro w x
    have hX_le : ∀ i, |X i (w i) x| ≤ 1 := by
      intro i
      have h1 : 0 ≤ (κ i (w i)).real (Iic x) := measureReal_nonneg
      have h2 : (κ i (w i)).real (Iic x) ≤ 1 := measureReal_le_one_of_prob (κ i (w i)) (Iic x)
      have h3 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
      have h4 : ν.real (Iic x) ≤ 1 := measureReal_le_one_of_prob ν (Iic x)
      simp only [X]; rw [abs_le]; constructor <;> linarith
    simp only [Xbar, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]
    calc (n : ℝ)⁻¹ * |∑ i, X i (w i) x|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i (w i) x| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
          gcongr with i _; exact hX_le i
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  -- Step 6: Chernoff bound via Markov + Jensen + Fubini + Hoeffding
  let ε : ℝ := t / (b - a)
  have hε : 0 ≤ ε := div_nonneg ht hba.le
  let c : ℝ := 4 * (n : ℝ) * ε
  have hc : 0 ≤ c := by positivity
  have hmeas_le : P.real {w | t ≤ OMA.S_mo_433629.w1 ν (OMA.S_mo_433629.empirical κ w)} ≤
      P.real {w | Real.exp (c * ε) ≤ Real.exp (c * Z w)} := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hw1_le] with w hw htw
    change t ≤ OMA.S_mo_433629.w1 ν (OMA.S_mo_433629.empirical κ w) at htw
    have hZ : ε ≤ Z w := by
      rw [div_le_iff₀ hba]
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ hc)
  have hZ_meas : Measurable Z :=
    hXbar_meas.abs.stronglyMeasurable.integral_prod_right.measurable
  have hZ_bound : ∀ w, |Z w| ≤ 1 := by
    intro w
    calc |Z w| ≤ ∫ x, |Xbar w x| ∂μ_ab := by
          rw [abs_of_nonneg (integral_nonneg fun x ↦ abs_nonneg _)]
      _ ≤ ∫ _x, (1 : ℝ) ∂μ_ab :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
            (ae_of_all _ fun x ↦ hXbar_bound w x)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hexpZ_int : Integrable (fun w ↦ Real.exp (c * Z w)) P := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
      (Real.exp c) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self (Z w), hZ_bound w])
  have hmarkov : P.real {w | Real.exp (c * ε) ≤ Real.exp (c * Z w)} ≤
      Real.exp (-c * ε) * ∫ w, Real.exp (c * Z w) ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun w ↦ (Real.exp_pos (c * Z w)).le)
      hexpZ_int (Real.exp (c * ε))
    have hpos : 0 < Real.exp (c * ε) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' hpos]
    simpa [Measure.real, mul_comm] using hm
  -- Jensen on μ_ab
  have hjensen : ∀ w, Real.exp (c * Z w) ≤ ∫ x, Real.exp (c * |Xbar w x|) ∂μ_ab := by
    intro w
    have h1 : c * Z w = ∫ x, c * |Xbar w x| ∂μ_ab := (integral_const_mul c _).symm
    rw [h1]
    have hfi : Integrable (fun x ↦ c * |Xbar w x|) μ_ab := by
      refine Integrable.of_bound
        ((measurable_const.mul (hXbar_meas.comp (measurable_const.prodMk measurable_id)).abs).aestronglyMeasurable)
        c (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (abs_nonneg _))]
      nlinarith [hXbar_bound w x]
    have hgi : Integrable (Real.exp ∘ fun x ↦ c * |Xbar w x|) μ_ab := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (hXbar_meas.comp (measurable_const.prodMk measurable_id)).abs)).aestronglyMeasurable
        (Real.exp c) (ae_of_all _ fun x ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hXbar_bound w x])
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hfi hgi
  -- Fubini on P × μ_ab
  have hprod_int : Integrable (fun q : (Fin n → Ω) × ℝ ↦ Real.exp (c * |Xbar q.1 q.2|)) (P.prod μ_ab) := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hXbar_meas.abs)).aestronglyMeasurable
      (Real.exp c) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [hXbar_bound q.1 q.2])
  have hint_expZ_le : ∫ w, Real.exp (c * Z w) ∂P ≤
      ∫ x, (∫ w, Real.exp (c * |Xbar w x|) ∂P) ∂μ_ab := by
    calc ∫ w, Real.exp (c * Z w) ∂P
        ≤ ∫ w, (∫ x, Real.exp (c * |Xbar w x|) ∂μ_ab) ∂P :=
          integral_mono hexpZ_int hprod_int.integral_prod_left hjensen
      _ = ∫ x, (∫ w, Real.exp (c * |Xbar w x|) ∂P) ∂μ_ab :=
          MeasureTheory.integral_integral_swap hprod_int
  -- Pointwise in x: MGF bound via product integral + Hoeffding's lemma
  have hmgf_x : ∀ x, ∫ w, Real.exp (c * |Xbar w x|) ∂P ≤ 2 * Real.exp (c ^ 2 / (8 * (n : ℝ))) := by
    intro x
    have hside : ∀ s : ℝ, ∫ w, Real.exp (s * Xbar w x) ∂P ≤ Real.exp (s ^ 2 / (8 * (n : ℝ))) := by
      intro s
      have hexp_prod : ∀ w, Real.exp (s * Xbar w x) = ∏ i : Fin n, Real.exp ((s / (n : ℝ)) * X i (w i) x) := by
        intro w
        rw [← Real.exp_sum]
        congr 1
        simp only [Xbar, ← Finset.mul_sum]
        ring
      simp_rw [hexp_prod]
      dsimp only [P]
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin n) (z : Ω) ↦ Real.exp ((s / (n : ℝ)) * X i z x))]
      have hfac : ∀ i : Fin n,
          ∫ z, Real.exp ((s / (n : ℝ)) * X i z x) ∂p i ≤ Real.exp ((s / (n : ℝ)) ^ 2 / 8) := by
        intro i
        have hm : AEMeasurable (fun z ↦ (κ i z).real (Iic x)) (p i) :=
          (ENNReal.measurable_toReal.comp (Kernel.measurable_coe (κ i) measurableSet_Iic)).aemeasurable
        have hb : ∀ᵐ z ∂p i, (κ i z).real (Iic x) ∈ Icc (0 : ℝ) 1 :=
          ae_of_all _ fun z ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob (κ i z) (Iic x)⟩
        have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb
        have hmean : (p i)[fun z ↦ (κ i z).real (Iic x)] = ν.real (Iic x) :=
          integral_kernel_real_Iic (p i) (κ i) ν (hbind i) x
        have hmgf := hsg.mgf_le (s / (n : ℝ))
        simp only [mgf, hmean] at hmgf
        calc ∫ z, Real.exp ((s / (n : ℝ)) * X i z x) ∂p i
            ≤ Real.exp ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * (s / (n : ℝ)) ^ 2 / 2) := hmgf
          _ = Real.exp ((s / (n : ℝ)) ^ 2 / 8) := by
              congr 1; norm_num; ring
      calc ∏ i : Fin n, ∫ z, Real.exp ((s / (n : ℝ)) * X i z x) ∂p i
          ≤ ∏ _i : Fin n, Real.exp ((s / (n : ℝ)) ^ 2 / 8) :=
            Finset.prod_le_prod (fun i _ ↦ integral_nonneg fun z ↦ (Real.exp_pos _).le) fun i _ ↦ hfac i
        _ = Real.exp (s ^ 2 / (8 * (n : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hn_ne]
    have hsplit : ∀ w, Real.exp (c * |Xbar w x|) ≤ Real.exp (c * Xbar w x) + Real.exp ((-c) * Xbar w x) := by
      intro w
      rcases le_total 0 (Xbar w x) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-c) * Xbar w x)]
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * Xbar w x)]
    have hint_s : ∀ s : ℝ, Integrable (fun w ↦ Real.exp (s * Xbar w x)) P := by
      intro s
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (hXbar_meas.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
        (Real.exp |s|) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by
        calc s * Xbar w x ≤ |s * Xbar w x| := le_abs_self _
          _ = |s| * |Xbar w x| := abs_mul s _
          _ ≤ |s| * 1 := by gcongr; exact hXbar_bound w x
          _ = |s| := mul_one _)
    calc ∫ w, Real.exp (c * |Xbar w x|) ∂P
        ≤ ∫ w, (Real.exp (c * Xbar w x) + Real.exp ((-c) * Xbar w x)) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            ((hint_s c).add (hint_s (-c))) (ae_of_all _ hsplit)
      _ = (∫ w, Real.exp (c * Xbar w x) ∂P) + (∫ w, Real.exp ((-c) * Xbar w x) ∂P) :=
          integral_add (hint_s c) (hint_s (-c))
      _ ≤ Real.exp (c ^ 2 / (8 * (n : ℝ))) + Real.exp ((-c) ^ 2 / (8 * (n : ℝ))) :=
          add_le_add (hside c) (hside (-c))
      _ = 2 * Real.exp (c ^ 2 / (8 * (n : ℝ))) := by ring_nf
  -- Combine everything
  have hfinal : ∫ w, Real.exp (c * Z w) ∂P ≤ 2 * Real.exp (c ^ 2 / (8 * (n : ℝ))) := by
    calc ∫ w, Real.exp (c * Z w) ∂P
        ≤ ∫ x, (∫ w, Real.exp (c * |Xbar w x|) ∂P) ∂μ_ab := hint_expZ_le
      _ ≤ ∫ _x, (2 * Real.exp (c ^ 2 / (8 * (n : ℝ)))) ∂μ_ab :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x ↦ integral_nonneg fun w ↦ (Real.exp_pos _).le)
            (integrable_const _) (ae_of_all _ hmgf_x)
      _ = 2 * Real.exp (c ^ 2 / (8 * (n : ℝ))) := by
          rw [integral_const, probReal_univ, one_smul]
  calc P.real {w | t ≤ OMA.S_mo_433629.w1 ν (OMA.S_mo_433629.empirical κ w)}
      ≤ Real.exp (-c * ε) * ∫ w, Real.exp (c * Z w) ∂P := hmeas_le.trans hmarkov
    _ ≤ Real.exp (-c * ε) * (2 * Real.exp (c ^ 2 / (8 * (n : ℝ)))) := by gcongr
    _ = 2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
        rw [show Real.exp (-c * ε) * (2 * Real.exp (c ^ 2 / (8 * (n : ℝ)))) =
          2 * (Real.exp (-c * ε) * Real.exp (c ^ 2 / (8 * (n : ℝ)))) by ring,
          ← Real.exp_add]
        congr 2
        simp only [c, ε]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hba_ne : b - a ≠ 0 := hba.ne'
        field_simp [hn_ne, hba_ne]
        ring
