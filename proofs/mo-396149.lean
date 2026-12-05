import OMAStatements.S_mo_396149
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap InnerProductSpace
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace OMA.S_mo_396149

variable {d : ℕ}

private lemma mollifier_eq_sub (x y : Space d) (n : ℕ) :
    mollifier x n y = mollifier 0 n (x - y) := by
  have h (z : Space d) : (bump x n) z = (bump (0 : Space d) n) (z - x) := by
    simp only [ContDiffBump.apply, bump, sub_zero]
  have hIntegral : (∫ z, (bump x n) z) = ∫ z, (bump (0 : Space d) n) z := by
    simp_rw [h]
    exact integral_sub_right_eq_self _ _
  rw [mollifier, mollifier, ContDiffBump.normed_def, ContDiffBump.normed_def, h, hIntegral,
    ← neg_sub, (bump (0 : Space d) n).neg]

private lemma paired_derivative (f : Space d → ℝ) (hf : ContDiff ℝ 1 f)
    (x v : Space d) (n : ℕ) :
    -(fourierDistribution f (frequencyProbe x v n)).re =
      ∫ y, mollifier x n y * fderiv ℝ f y v := by
  let ρ := mollifier x n
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ := (bump x n).contDiff_normed
  have hρc : HasCompactSupport ρ := (bump x n).hasCompactSupport_normed
  have hdf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdρ : Continuous (fun y => fderiv ℝ ρ y v) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space d)))
    ((hdf.mul hρ.continuous).integrable_of_hasCompactSupport hρc.mul_left)
    ((hf.continuous.mul hdρ).integrable_of_hasCompactSupport
      (hρc.fderiv_apply ℝ v).mul_left)
    ((hf.continuous.mul hρ.continuous).integrable_of_hasCompactSupport hρc.mul_left)
    (fun y _ => hf.differentiable one_ne_zero y)
    (fun y _ => hρ.differentiable (by simp) y)
  unfold fourierDistribution frequencyProbe
  simp only [FourierTransform.fourier_fourierInv_eq]
  change -(∫ y, (f y : ℂ) * ((fderiv ℝ ρ y v : ℝ) : ℂ)).re = _
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, hparts, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private lemma recoveredDerivative_eq (f : Space d → ℝ) (hf : ContDiff ℝ 1 f)
    (x v : Space d) :
    recoveredDerivative (fourierDistribution f) x v = fderiv ℝ f x v := by
  apply Tendsto.limUnder_eq
  simp_rw [paired_derivative f hf, mollifier_eq_sub x]
  have hdf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Space d))) (φ := bump (0 : Space d))
    tendsto_one_div_add_atTop_nhds_zero_nat hdf x
  simpa only [convolution_lsmul_swap, smul_eq_mul, mollifier] using h

private lemma integral_schwartz_eq_charFun (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (g : 𝓢(Space d, ℂ)) :
    (∫ x, g x ∂μ) =
      ∫ ξ, (𝓕 g : 𝓢(Space d, ℂ)) ξ * charFun μ ((2 * Real.pi) • ξ) := by
  let γ : 𝓢(Space d, ℂ) := 𝓕 g
  have hr : Continuous (fun p : Space d × Space d => (-innerₗ (Space d)) p.1 p.2) :=
    continuous_inner.neg
  have hinv (x : Space d) :
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Space d)) γ x = g x := by
    change 𝓕⁻ (γ : Space d → ℂ) x = g x
    rw [← SchwartzMap.fourierInv_coe, show 𝓕⁻ γ = g from
      FourierTransform.fourierInv_fourier_eq g]
  have hchar (ξ : Space d) :
      VectorFourier.fourierIntegral Real.fourierChar μ (-innerₗ (Space d)).flip
        (fun _ => (1 : ℂ)) ξ = charFun μ ((2 * Real.pi) • ξ) := by
    have hflip : (-innerₗ (Space d)).flip = -innerₗ (Space d) := by
      ext x y
      simp [real_inner_comm]
    rw [hflip, charFun_apply, VectorFourier.fourierIntegral]
    apply integral_congr_ae
    filter_upwards with x
    simp [Real.fourierChar_apply, Circle.smul_def, real_inner_smul_right]
  simpa only [hinv, hchar, mul_one, ContinuousLinearMap.mul_apply'] using
    VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := volume) (ν := μ) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hr γ.integrable
      (integrable_const (1 : ℂ))

private lemma spectralIntegral_eq (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (g : Space d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (n : ℕ) :
    spectralIntegral (charFun μ) g n = ∫ x, smoothWeight g n x ∂μ := by
  have hbc : HasCompactSupport (mollifier (0 : Space d) n) :=
    (bump (0 : Space d) n).hasCompactSupport_normed
  have hcs : HasCompactSupport (smoothWeight g n) := HasCompactSupport.convolution (lsmul ℝ ℝ) hbc hgc
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothWeight g n) :=
    hbc.contDiff_convolution_left _ (bump (0 : Space d) n).contDiff_normed hg.locallyIntegrable
  let G : 𝓢(Space d, ℂ) := (HasCompactSupport.comp_left hcs Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hsm)
  exact (congrArg Complex.re (integral_schwartz_eq_charFun μ G).symm).trans (by
    change (∫ x, (smoothWeight g n x : ℂ) ∂μ).re = _
    simp [integral_complex_ofReal])

private lemma tendsto_spectralIntegral (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (g : Space d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (spectralIntegral (charFun μ) g) atTop (𝓝 (∫ x, g x ∂μ)) := by
  rw [show spectralIntegral (charFun μ) g = _ from funext (spectralIntegral_eq μ g hg hgc)]
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((bump (0 : Space d) n).hasCompactSupport_normed.continuous_convolution_left
      (lsmul ℝ ℝ) (bump (0 : Space d) n).continuous_normed
      (hg.integrable_of_hasCompactSupport hgc).locallyIntegrable).aestronglyMeasurable
  · exact integrable_const C
  · intro n
    filter_upwards with x
    let ρ := mollifier (0 : Space d) n
    have hρ : ∀ y : Space d, 0 ≤ ρ y := (bump 0 n).nonneg_normed
    have hρi : Integrable ρ := (bump 0 n).integrable_normed
    change ‖∫ y, ρ y • g (x - y)‖ ≤ C
    calc
      _ ≤ ∫ y, ‖ρ y • g (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ y * C := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · exact hρi.mul_const C
        · exact Eventually.of_forall fun y => by
            change ‖ρ y • g (x - y)‖ ≤ ρ y * C
            rw [norm_smul, Real.norm_eq_abs (ρ y), abs_of_nonneg (hρ y)]
            exact mul_le_mul_of_nonneg_left (hC _) (hρ y)
      _ = C := by
        have hone : (∫ y, ρ y) = 1 := (bump (0 : Space d) n).integral_normed
        rw [integral_mul_const, hone, one_mul]
  · exact Eventually.of_forall fun x =>
      ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Space d)))
        (φ := bump 0) tendsto_one_div_add_atTop_nhds_zero_nat hg x

private lemma integral_eq_iSup_spectral (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (g : Space d → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ) =
      ⨆ R : ℕ, ENNReal.ofReal (limUnder atTop (spectralIntegral (charFun μ)
        (fun x => energyCutoff R x * g x))) := by
  let weight (R : ℕ) (x : Space d) := energyCutoff R x * g x
  have hw (R : ℕ) : Continuous (weight R) :=
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))).mul hg
  have hwc (R : ℕ) : HasCompactSupport (weight R) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space d) ((R : ℝ) + 1))
    intro x hx
    have hx' : (R : ℝ) + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
    change energyCutoff R x * g x = 0
    rw [energyCutoff, max_eq_left (le_trans (min_le_right ..) (sub_nonpos.mpr hx'.le)), zero_mul]
  have hnon (R : ℕ) (x : Space d) : 0 ≤ weight R x :=
    mul_nonneg (le_max_left _ _) (hn x)
  have hlim (R : ℕ) :
      limUnder atTop (spectralIntegral (charFun μ) (weight R)) = ∫ x, weight R x ∂μ :=
    (tendsto_spectralIntegral μ (weight R) (hw R) (hwc R)).limUnder_eq
  have hSup (x : Space d) : (⨆ R : ℕ, ENNReal.ofReal (weight R x)) = ENNReal.ofReal (g x) := by
    apply le_antisymm
    · apply iSup_le
      intro R
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right
        (max_le zero_le_one (min_le_left _ _)) (hn x)).trans_eq (one_mul _)
    · obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
      have h : energyCutoff R x = 1 := by
        rw [energyCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
      exact le_iSup_of_le R (by simp [weight, h])
  calc
    _ = ∫⁻ x, (⨆ R : ℕ, ENNReal.ofReal (weight R x)) ∂μ := lintegral_congr fun x => (hSup x).symm
    _ = ⨆ R : ℕ, ∫⁻ x, ENNReal.ofReal (weight R x) ∂μ := by
      apply lintegral_iSup (fun R => (hw R).measurable.ennreal_ofReal)
      intro R S hRS x
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (max_le_max_left _ (min_le_min_left _ (by gcongr))) (hn x)
    _ = _ := by
      congr with R
      rw [hlim R, ofReal_integral_eq_lintegral_ofReal
        ((hw R).integrable_of_hasCompactSupport (hwc R)) (Eventually.of_forall (hnon R))]

private lemma recoveredEnergyDensity_eq (f : Space d → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Space d) :
    (∑ j : Fin d, recoveredDerivative (fourierDistribution f) x
      (EuclideanSpace.basisFun (Fin d) ℝ j) ^ 2) = ‖gradient f x‖ ^ 2 := by
  have hgrad (v : Space d) : fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
    rw [← toDual_apply_apply, gradient, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [recoveredDerivative_eq f hf, hgrad]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_left (gradient f x)

/-- For integrable functions, the Fourier distribution pairs with tests through the
ordinary Fourier transform. -/
theorem fourierDistribution_eq_integral (f : Space d → ℝ) (hf : Integrable f)
    (φ : FourierTest d) :
    fourierDistribution f φ = ∫ ξ, 𝓕 (fun x => (f x : ℂ)) ξ * φ.val ξ := by
  have hfℂ : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact real_inner_comm (x : Space d) (y : Space d)
  symm
  unfold fourierDistribution
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq]
  simpa only [hflip, ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
    innerₗ_apply_apply] using
    VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (L := innerₗ (Space d)) (μ := volume) (ν := volume)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner
      hfℂ φ.val.integrable

end OMA.S_mo_396149

open OMA.S_mo_396149 in
theorem OMA.solution : type_of% @OMA.S_mo_396149.main := by
  intro d μ _ f hf
  unfold spectralEnergy
  simp_rw [recoveredEnergyDensity_eq f hf]
  have hgradient : Continuous (gradient f) :=
    (toDual ℝ (Space d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  exact integral_eq_iSup_spectral μ _ (hgradient.norm.pow 2) (fun x => sq_nonneg _)

namespace OMA

open S_mo_396149 ProbabilityTheory

/-- The Gaussian case with its characteristic function evaluated explicitly. -/
theorem spectralEnergy_stdGaussian (d : ℕ) (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫⁻ x, ENNReal.ofReal (‖gradient f x‖ ^ 2) ∂(stdGaussian (Space d))) =
      spectralEnergy (fourierDistribution f) (fun t => Complex.exp (- ‖t‖ ^ 2 / 2)) := by
  simpa only [show charFun (stdGaussian (Space d)) = _ from funext charFun_stdGaussian] using
    (solution d (stdGaussian (Space d)) f hf)

/-- Normalized Euclidean surface measure on the unit sphere in positive dimension,
pushed forward to the ambient Euclidean space. -/
noncomputable def uniformUnitSphere (d : ℕ) : ProbabilityMeasure (Space (d + 1)) := by
  letI : Nonempty (Metric.sphere (0 : Space (d + 1)) 1) :=
    Set.nonempty_coe_sort.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
  let surface : FiniteMeasure (Metric.sphere (0 : Space (d + 1)) 1) :=
    ⟨(volume : Measure (Space (d + 1))).toSphere, inferInstance⟩
  exact surface.normalize.map (f := Subtype.val) measurable_subtype_coe.aemeasurable

/-- The ambient Dirichlet energy for the uniform distribution on the unit sphere. -/
theorem spectralEnergy_uniformUnitSphere (d : ℕ) (f : Space (d + 1) → ℝ)
    (hf : ContDiff ℝ 1 f) :
    (∫⁻ x, ENNReal.ofReal (‖gradient f x‖ ^ 2) ∂(uniformUnitSphere d : Measure _)) =
      spectralEnergy (fourierDistribution f) (charFun (uniformUnitSphere d : Measure _)) :=
  solution (d + 1) (uniformUnitSphere d : Measure _) f hf

end OMA
