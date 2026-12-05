import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0), Cylinder/Estimate and its dependencies. -/
-- OAI.Analysis.PDE.Concentration.WeakLaplacian
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem continuous_laplacian_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hd.fderiv_right (by norm_num)
  exact (hdd.continuous.clm_apply continuous_const).clm_apply continuous_const

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem second_directional_eq_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x) (differentiableAt_const v)]
  simp

theorem integral_second_directional_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (v : E) :
    (∫ x, f x * fderiv ℝ (fun y => fderiv ℝ η y v) x v) =
      ∫ x, η x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hdf : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdη : ContDiff ℝ 1 (fun x => fderiv ℝ η x v) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hddf : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    (hdf.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hddη : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v) :=
    (hdη.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hsη := hs.fderiv_apply ℝ v
  have hssη := hsη.fderiv_apply ℝ v
  have hfirst := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hddf.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hdf.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hdf.differentiable (by norm_num) x)
    (fun x _ => hη.differentiable (by norm_num) x)
  have hsecond := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hf.continuous.mul hddη).integrable_of_hasCompactSupport hssη.mul_left)
    ((hf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hdη.differentiable (by norm_num) x)
  rw [hsecond, hfirst, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

theorem integral_laplacian_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ x, (Δ η) x * f x) = ∫ x, η x * (Δ f) x := by
  let v := stdOrthonormalBasis ℝ E
  have hformula (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
      Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g v]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      second_directional_eq_hessian hg]
  simp_rw [hformula η hη, hformula f hf, Finset.sum_mul, Finset.mul_sum]
  have hL (i) : Integrable (fun x =>
      fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i) * f x) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ η y (v i)) :=
      (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hdd.mul hf.continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (v i)).fderiv_apply ℝ (v i)).mul_right
  have hR (i) : Integrable (fun x =>
      η x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hη.continuous.mul hdd).integrable_of_hasCompactSupport hs.mul_right
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using integral_second_directional_test hf hη hs (v i)

/-- A classical C² function satisfying the weak Laplacian identity has
the stated pointwise Laplacian. The integration by parts and test-function
uniqueness steps are proved, rather than included as assumptions. -/
theorem laplacian_eq_of_weak_identity {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : Continuous g)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ x, (Δ η) x * f x) = ∫ x, η x * g x) : Δ f = g := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  apply Measure.eq_of_ae_eq (μ := volume) _ hΔ hg
  apply ae_eq_of_integral_contDiff_smul_eq hΔ.locallyIntegrable hg.locallyIntegrable
  intro η hη hs
  simp only [smul_eq_mul]
  rw [← integral_laplacian_test hf (hη.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)) hs]
  exact hweak η hη hs

theorem nonpos_of_nonpositive_test_integrals {g : E → ℝ} (hg : Continuous g)
    {U : Set E} (hU : IsOpen U)
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) → (∫ x, η x * g x) ≤ 0) :
    ∀ x ∈ U, g x ≤ 0 := by
  intro x hx
  by_contra! hpos
  have hnb : U ∩ {y | 0 < g y} ∈ nhds x :=
    inter_mem (hU.mem_nhds hx) ((isOpen_lt continuous_const hg).mem_nhds hpos)
  obtain ⟨η, hsU, hs, hη, hrange, hxη⟩ := exists_contDiff_tsupport_subset (n := ⊤) hnb
  have hηnonneg (y : E) : 0 ≤ η y := (hrange ⟨y, rfl⟩).1
  have hnonneg (y : E) : 0 ≤ η y * g y := by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hηnonneg y) (hsU (subset_tsupport η hy)).2.le
  have hprod : Continuous (fun y => η y * g y) := hη.continuous.mul hg
  have hpositive : 0 < ∫ y, η y * g y :=
    hprod.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hs.mul_right hnonneg
      (by simpa only [hxη, one_mul] using hpos.ne')
  exact (htest η hη hs (hsU.trans Set.inter_subset_left) hηnonneg).not_gt hpositive

/-- A weak upper Laplacian bound gives the classical upper bound, including
on an open subdomain when tests are required to be supported there. -/
theorem laplacian_le_of_weak_inequality {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {U : Set E} (hU : IsOpen U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  have hnonpos : ∀ x ∈ U, Δ f x - δ ≤ 0 :=
    nonpos_of_nonpositive_test_integrals (g := fun x => Δ f x - δ)
      (hΔ.sub continuous_const) hU (by
    intro η hη hs hsU hn
    have hi₁ : Integrable (fun x => η x * Δ f x) :=
      (hη.continuous.mul hΔ).integrable_of_hasCompactSupport hs.mul_right
    have hi₂ : Integrable (fun x => η x * δ) :=
      (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, integral_mul_const,
      ← integral_laplacian_test hf (hη.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)) hs]
    linarith [hweak η hη hs hsU hn])
  intro x hx
  exact sub_nonpos.mp (hnonpos x hx)

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.MeanKernel
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

noncomputable def meanWeight (x : E) : ℝ := 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_meanPotential : ContDiff ℝ ∞ (meanPotential : E → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

omit [FiniteDimensional ℝ E] in
theorem contDiff_meanWeight : ContDiff ℝ ∞ (meanWeight : E → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  exact contDiff_const.mul (hd.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_nonneg (x : E) : 0 ≤ meanPotential x := expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_nonneg (x : E) : 0 ≤ meanWeight x :=
  mul_nonneg (by norm_num) expNegInvGlue.monotone.deriv_nonneg

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_zero {x : E} (hx : 1 ≤ ‖x‖) : meanPotential x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_zero {x : E} (hx : 1 < ‖x‖) : meanWeight x = 0 := by
  have hs : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
  have he : expNegInvGlue =ᶠ[𝓝 (1 - ‖x‖ ^ 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
  simp only [meanWeight, he.deriv_eq, deriv_const, mul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_support : tsupport (meanPotential : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanPotential_zero (le_of_lt (lt_of_not_ge hn)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_support : tsupport (meanWeight : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanWeight_zero (lt_of_not_ge hn))

theorem hasCompactSupport_meanPotential : HasCompactSupport (meanPotential : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanPotential_support

theorem hasCompactSupport_meanWeight : HasCompactSupport (meanWeight : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanWeight_support

omit [FiniteDimensional ℝ E] in
theorem fderiv_meanPotential (x y : E) :
    fderiv ℝ meanPotential x y = -meanWeight x * ⟪x, y⟫_ℝ := by
  have hs := ((show ContDiff ℝ ∞ expNegInvGlue from
    expNegInvGlue.contDiff).differentiable (by simp) (1 - ‖x‖ ^ 2)).hasDerivAt
  have hi := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h := hs.comp_hasFDerivAt x hi
  change HasFDerivAt (meanPotential : E → ℝ) _ x at h
  rw [h.fderiv]
  simp [meanWeight]
  ring

variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem integrable_meanWeight : Integrable (meanWeight : E → ℝ) :=
  contDiff_meanWeight.continuous.integrable_of_hasCompactSupport hasCompactSupport_meanWeight

theorem integral_meanWeight_pos [Nontrivial E] : 0 < ∫ x : E, meanWeight x := by
  have hd : deriv expNegInvGlue 1 = expNegInvGlue 1 := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) 1).deriv
  apply contDiff_meanWeight.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : E)) hasCompactSupport_meanWeight meanWeight_nonneg
  simp only [meanWeight, norm_zero, zero_pow two_ne_zero, sub_zero, hd]
  exact ne_of_gt (mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_pos {x : E} (hx : ‖x‖ < 1) : 0 < meanWeight x := by
  have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd (t : ℝ) : deriv expNegInvGlue t = (t⁻¹) ^ 2 * expNegInvGlue t := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) t).deriv
  rw [meanWeight, hd]
  exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (inv_pos.mpr ht)) (expNegInvGlue.pos_of_pos ht))

omit [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_lower_on_half_ball : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    ⟨0, by simp⟩ contDiff_meanWeight.continuous.continuousOn
  refine ⟨meanWeight x, meanWeight_pos ?_, hmin⟩
  have hn : ‖x‖ ≤ 1 / 2 := by simpa using hx
  linarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.MeanIdentity
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A radial weighted mean identity, obtained by actual integration by parts.
Its positive compact potential turns the sign of the Laplacian into the
monotonicity of local spatial averages. -/
theorem integral_mean_radial_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x, meanWeight x * fderiv ℝ f x x) = ∫ x, meanPotential x * Δ f x := by
  let v := stdOrthonormalBasis ℝ E
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD (i) : ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i)) :=
    hdf.clm_apply contDiff_const
  have hDD (i) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    ((hD i).fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply
      continuous_const
  have hL (i) : Integrable (fun x => meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) :=
    ((contDiff_meanWeight.continuous.mul (continuous_id.inner continuous_const)).mul
      (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanWeight.mul_right.mul_right)
  have hR (i) : Integrable (fun x => meanPotential x *
      fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    (contDiff_meanPotential.continuous.mul (hDD i)).integrable_of_hasCompactSupport
      hasCompactSupport_meanPotential.mul_right
  have hIBP (i) :
      (∫ x, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) =
        ∫ x, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    have hpD : Continuous (fun x : E => fderiv ℝ meanPotential x (v i)) :=
      (contDiff_meanPotential.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuous.clm_apply
        continuous_const
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E))
      ((hpD.mul (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanPotential.fderiv_apply ℝ (v i)).mul_right)
      (hR i)
      ((contDiff_meanPotential.continuous.mul (hD i).continuous).integrable_of_hasCompactSupport
        hasCompactSupport_meanPotential.mul_right)
      (fun x _ => contDiff_meanPotential.differentiable (by simp) x)
      (fun x _ => (hD i).differentiable (by norm_num) x)
    simp_rw [fderiv_meanPotential, neg_mul, integral_neg, neg_neg] at hh
    exact hh.symm
  have he (x : E) : meanWeight x * fderiv ℝ f x x =
      ∑ i, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i) := by
    have hsum := congrArg (fderiv ℝ f x) (v.sum_repr' x)
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    ring
  have hΔ (x : E) : meanPotential x * Δ f x =
      ∑ i, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_directional_eq_hessian hf]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [he, hΔ]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  exact Finset.sum_congr rfl (fun i _ => hIBP i)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem laplacian_affine_dilate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) (r : ℝ) (x : E) :
    Δ (fun y => f (a + r • y)) x = r ^ 2 * Δ f (a + r • x) := by
  have hg : ContDiff ℝ 2 (fun y => f (a + y)) := hf.comp (contDiff_const.add contDiff_id)
  have hh := iteratedFDeriv_comp_const_smul r hg
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [show (fun y => f (a + r • y)) = (fun y => (fun z => f (a + z)) (r • y)) from rfl, hh]
  simp only [iteratedFDeriv_comp_add_left, smul_apply, smul_eq_mul,
    Finset.mul_sum]

theorem mean_radial_derivative_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ Metric.closedBall (0 : E) 1, Δ f x ≤ 0) :
    (∫ x, meanWeight x * fderiv ℝ f x x) ≤ 0 := by
  rw [integral_mean_radial_derivative hf]
  apply integral_nonpos
  intro x
  change meanPotential x * Δ f x ≤ 0
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · exact mul_nonpos_of_nonneg_of_nonpos (meanPotential_nonneg x) (hΔ x hx)
  · have hn : 1 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [meanPotential_zero hn.le, zero_mul]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.WeightedAverage
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

noncomputable def weightedBallAverage (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, meanWeight y * f (x + r • y)

theorem hasDerivAt_weightedBallAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (weightedBallAverage f x)
      (∫ y, meanWeight y * fderiv ℝ f (x + r • y) y) r := by
  have hdf := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous
  have hc : Continuous (fun p : ℝ × E => meanWeight p.2 * fderiv ℝ f (x + p.1 • p.2) p.2) :=
    (contDiff_meanWeight.continuous.comp continuous_snd).mul
      ((hdf.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let β : ContDiffBump (0 : E) :=
    {rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  have hb : Integrable (fun y : E => D * β y) :=
    (continuous_const.mul β.continuous).integrable_of_hasCompactSupport β.hasCompactSupport.mul_left
  have hd (s : ℝ) (y : E) : HasDerivAt (fun t : ℝ => meanWeight y * f (x + t • y))
      (meanWeight y * fderiv ℝ f (x + s • y) y) s := by
    have hg : HasDerivAt (fun t : ℝ => x + t • y) y s :=
      by simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hf.differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hg).const_mul
      (meanWeight y)
  have hF (s : ℝ) : Continuous (fun y : E => meanWeight y * f (x + s • y)) :=
    contDiff_meanWeight.continuous.mul (hf.continuous.comp (continuous_const.add (continuous_id.const_smul s)))
  have hcont' : Continuous (fun y : E => meanWeight y * fderiv ℝ f (x + r • y) y) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E)) (F := fun s y => meanWeight y * f (x + s • y))
    (F' := fun s y => meanWeight y * fderiv ℝ f (x + s • y) y)
    (closedBall_mem_nhds r (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).integrable_of_hasCompactSupport hasCompactSupport_meanWeight.mul_right)
    hcont'.aestronglyMeasurable (bound := fun y => D * β y) ?_ hb
    (Filter.Eventually.of_forall (fun y s _ => hd s y))
  · exact h.2
  · apply Filter.Eventually.of_forall
    intro y s hs
    by_cases hy : y ∈ closedBall (0 : E) 1
    · have he : β y = 1 := β.one_of_mem_closedBall hy
      rw [he, mul_one]
      exact (hC (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
    · have hw : meanWeight y = 0 := by
        apply meanWeight_zero
        simpa only [mem_closedBall, dist_zero_right, not_le] using hy
      rw [hw, zero_mul, norm_zero]
      exact mul_nonneg hD β.nonneg

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.LocalSupermean
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem derivative_weightedBallAverage_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    deriv (weightedBallAverage f x) r ≤ 0 := by
  let g : E → ℝ := fun y => f (x + r • y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hnonpos : (∫ y, meanWeight y * fderiv ℝ g y y) ≤ 0 :=
    mean_radial_derivative_nonpos hg (by
      intro y hy
      change Δ (fun y => f (x + r • y)) y ≤ 0
      rw [laplacian_affine_dilate hf]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hΔ _ _)
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
      exact (mul_le_of_le_one_right hr.le hy').trans hrR)
  have hdg (y : E) : fderiv ℝ g y y = r * fderiv ℝ f (x + r • y) y := by
    have hin : HasFDerivAt (fun z : E => x + r • z) (r • ContinuousLinearMap.id ℝ E) y :=
      (((ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul r).const_add x
    have h := (hf.differentiable (by norm_num) (x + r • y)).hasFDerivAt.comp y hin
    change HasFDerivAt g _ y at h
    rw [h.fderiv]
    simp
  have he : r * deriv (weightedBallAverage f x) r = ∫ y, meanWeight y * fderiv ℝ g y y := by
    rw [(hasDerivAt_weightedBallAverage hf x r).deriv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hdg]
    ring
  have hprod : r * deriv (weightedBallAverage f x) r ≤ 0 := he.symm ▸ hnonpos
  nlinarith

/-- A genuine deterministic local supermean inequality for a C² function
whose Laplacian is nonpositive only on the ball in question. -/
theorem weightedBallAverage_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R : ℝ} (hR : 0 ≤ R) (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R ≤ f x * ∫ y : E, meanWeight y := by
  have hd : Differentiable ℝ (weightedBallAverage f x) :=
    fun r => (hasDerivAt_weightedBallAverage hf x r).differentiableAt
  have hm : AntitoneOn (weightedBallAverage f x) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro r hr
    rw [interior_Icc] at hr
    exact derivative_weightedBallAverage_nonpos hf x hr.1 hr.2.le hΔ
  have he : weightedBallAverage f x 0 = f x * ∫ y : E, meanWeight y := by
    simp [weightedBallAverage, integral_const_mul, mul_comm]
  rw [← he]
  exact hm ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR

/-- The compact positive weight is normalized by its proved positive mass;
thus this is an actual probability average, not an assumed mean operator. -/
theorem normalized_weightedBallAverage_le [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (x : E) {R : ℝ} (hR : 0 ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr (weightedBallAverage_le hf x hR hΔ)

/-- Only local C² regularity is needed for supermean on a smaller closed ball.
The global representative used in the proof is constructed by a cutoff. -/
theorem weightedBallAverage_le_of_contDiffOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hball : closedBall x R ⊆ U) (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r ≤ f x * ∫ y : E, meanWeight y := by
  let β : ContDiffBump x :=
    {rIn := (r + R) / 2, rOut := R, rIn_pos := by linarith,
      rIn_lt_rOut := by linarith}
  let F : E → ℝ := fun y => β y * f y
  have hsupport : tsupport β ⊆ U := by
    rw [β.tsupport_eq]
    exact hball
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · exact β.contDiffAt.mul ((hf y (hsupport hy)).contDiffAt (hU.mem_nhds (hsupport hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [F, hz]
  have he (y : E) (hy : y ∈ closedBall x r) : F =ᶠ[nhds y] f := by
    have hyn : y ∈ ball x β.rIn := by
      change dist y x < (r + R) / 2
      have hy' : dist y x ≤ r := hy
      linarith
    filter_upwards [β.eventuallyEq_one_of_mem_ball hyn] with z hz
    change β z = 1 at hz
    simp [F, hz]
  have hFF : weightedBallAverage F x r = weightedBallAverage f x r := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hw : meanWeight y = 0
    · simp only [hw, zero_mul]
    · have hy : y ∈ closedBall (0 : E) 1 := meanWeight_support (subset_tsupport _ hw)
      have hp : x + r • y ∈ closedBall x r := by
        simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr]
        have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
        exact mul_le_of_le_one_right hr hy'
      rw [(he _ hp).self_of_nhds]
  have hbound := weightedBallAverage_le hF x hr (fun y hy => by
    rw [(laplacian_congr_nhds (he y hy)).self_of_nhds]
    exact hΔ y hy)
  rw [hFF, (he x (mem_closedBall_self hr)).self_of_nhds] at hbound
  exact hbound

theorem normalized_weightedBallAverage_le_of_contDiffOn [Nontrivial E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr
    (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball hΔ)

/-- Harmonic functions have exact weighted means, providing the equality
needed for the logarithmic annulus comparison functions. -/
theorem weightedBallAverage_eq_of_harmonic {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y = 0) :
    weightedBallAverage f x r = f x * ∫ y : E, meanWeight y := by
  apply le_antisymm (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball
    (fun y hy => (hΔ y hy).le))
  have hneg := weightedBallAverage_le_of_contDiffOn hU hf.neg x hr hrR hball (by
    intro y hy
    change Δ (-f) y ≤ 0
    rw [laplacian_neg]
    simp [hΔ y hy])
  have he : weightedBallAverage (-f) x r = -weightedBallAverage f x r := by
    simp only [weightedBallAverage, Pi.neg_apply, mul_neg, integral_neg]
  change weightedBallAverage (-f) x r ≤ (-f) x * ∫ y : E, meanWeight y at hneg
  rw [he] at hneg
  simp only [Pi.neg_apply, neg_mul] at hneg
  linarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Annulus
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- The exact logarithmic harmonic barrier for a planar annulus. -/
noncomputable def annulusLog (a b : ℝ) (z : ℂ) : ℝ :=
  (Real.log ‖z‖ - Real.log a) / (Real.log b - Real.log a)

theorem harmonicAt_annulusLog (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (annulusLog a b) z := by
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
    analyticAt_id.harmonicAt_log_norm hz
  have h := (hlog.sub (harmonicAt_const (Real.log a))).const_smul
    (c := (Real.log b - Real.log a)⁻¹)
  convert h using 1
  funext w
  simp [annulusLog, div_eq_mul_inv, mul_comm]

theorem annulusLog_inner (a b : ℝ) {z : ℂ} (hz : ‖z‖ = a) : annulusLog a b z = 0 := by
  simp [annulusLog, hz]

theorem annulusLog_outer {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : ‖z‖ = b) : annulusLog a b z = 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  simp [annulusLog, hz, hd.ne']

theorem annulusLog_mem_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (haz : a ≤ ‖z‖) (hzb : ‖z‖ ≤ b) : annulusLog a b z ∈ Icc 0 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have hla : Real.log a ≤ Real.log ‖z‖ := Real.log_le_log ha haz
  have hlb : Real.log ‖z‖ ≤ Real.log b := Real.log_le_log (ha.trans_le haz) hzb
  constructor
  · exact div_nonneg (sub_nonneg.mpr hla) hd.le
  · exact (div_le_one hd).mpr (sub_le_sub_right hlb _)

theorem annulusLog_weighted_mean (a b : ℝ) (z : ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hR : R < ‖z‖) :
    weightedBallAverage (annulusLog a b) z r =
      annulusLog a b z * ∫ y : ℂ, meanWeight y := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hh : HarmonicOnNhd (annulusLog a b) ({0}ᶜ : Set ℂ) := by
    intro w hw
    exact harmonicAt_annulusLog a b (by simpa using hw)
  have hball : closedBall z R ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hz
    subst w
    have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_left] using hw
    linarith
  apply weightedBallAverage_eq_of_harmonic hU hh.contDiffOn z hr hrR hball
  intro w hw
  exact (hh w (hball (closedBall_subset_closedBall hrR.le hw))).2.self_of_nhds

/-- The first logarithmic barrier value appearing in the cylinder argument. -/
theorem annulusLog_at_four_a {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = 4 * a) :
    annulusLog (2 * a) 1 z = Real.log 2 / Real.log (1 / (2 * a)) := by
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  have ha0 := ha.ne'
  have hnum : Real.log (4 * a) - Real.log (2 * a) = Real.log 2 := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha0,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [h4]
    ring
  rw [annulusLog, hz, hnum, Real.log_div one_ne_zero h2a, Real.log_one]

theorem annulusLog_complement {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : z ≠ 0) :
    1 - annulusLog a b z = Real.log (b / ‖z‖) / Real.log (b / a) := by
  have hb := ha.trans hab
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hd : Real.log b - Real.log a ≠ 0 := (sub_pos.mpr (Real.log_lt_log ha hab)).ne'
  rw [annulusLog, Real.log_div hb.ne' hn, Real.log_div hb.ne' ha.ne']
  field_simp
  ring

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.RadialBarrier
section

namespace OAI.Analysis.PDE.Concentration

open Set

/-- A logarithmic barrier whose positive radial Laplacian absorbs the
zeroth-order term produced by averaging over a fixed real-time interval. -/
noncomputable def cylinderRadialBarrier (r : ℝ) : ℝ :=
  (1 + r ^ 2 / 100) * (Real.log 3 - Real.log r) + (r ^ 2 - 9) / 100

noncomputable def cylinderRadialBarrierDeriv (r : ℝ) : ℝ :=
  r / 50 * (Real.log 3 - Real.log r) + r / 100 - 1 / r

theorem contDiffOn_cylinderRadialBarrier :
    ContDiffOn ℝ 2 cylinderRadialBarrier (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact ((contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 100)).mul
    (contDiffOn_const.sub hl)).add (((contDiffOn_id.pow 2).sub contDiffOn_const).div_const 100)

theorem hasDerivAt_cylinderRadialBarrier {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrier (cylinderRadialBarrierDeriv r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have hsq := (hasDerivAt_id r).pow 2
  have h := (((hsq.div_const 100).const_add 1).mul hlog).add
    ((hsq.sub_const 9).div_const 100)
  convert h using 1 <;> try rfl
  · dsimp [cylinderRadialBarrierDeriv]
    field_simp
    ring

theorem hasDerivAt_cylinderRadialBarrierDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrierDeriv
      ((Real.log 3 - Real.log r) / 50 - 1 / 100 + 1 / r ^ 2) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have h := ((((hasDerivAt_id r).div_const 50).mul hlog).add
    ((hasDerivAt_id r).div_const 100)).sub ((hasDerivAt_id r).inv hr.ne')
  convert h using 1 <;> try rfl
  · funext x
    simp [cylinderRadialBarrierDeriv, one_div]
  · dsimp only [id_eq]
    field_simp
    ring

theorem cylinderRadialBarrier_radial_laplacian {r : ℝ} (hr : 0 < r) :
    deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r =
      (Real.log 3 - Real.log r) / 25 := by
  have he : deriv cylinderRadialBarrier =ᶠ[nhds r] cylinderRadialBarrierDeriv := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderRadialBarrier hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderRadialBarrierDeriv hr).deriv,
    (hasDerivAt_cylinderRadialBarrier hr).deriv]
  dsimp [cylinderRadialBarrierDeriv]
  field_simp
  ring

@[simp] theorem cylinderRadialBarrier_three : cylinderRadialBarrier 3 = 0 := by
  norm_num [cylinderRadialBarrier]

theorem cylinderRadialBarrier_bounds {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    (Real.log 3 - Real.log r) / 2 ≤ cylinderRadialBarrier r ∧
      cylinderRadialBarrier r ≤ 2 * (Real.log 3 - Real.log r) := by
  let t := Real.log 3 - Real.log r
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr hr3)
  have hl : Real.log (r / 3) ≤ r / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hr.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hl
  have hquad : 9 - r ^ 2 ≤ 18 * t := by
    dsimp [t]
    nlinarith [sq_nonneg (r - 3)]
  have hr2 : r ^ 2 ≤ 9 := by nlinarith
  have hmul : r ^ 2 * t ≤ 9 * t := mul_le_mul_of_nonneg_right hr2 ht
  have hnonneg : 0 ≤ r ^ 2 * t := mul_nonneg (sq_nonneg r) ht
  change t / 2 ≤ (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ∧
    (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ≤ 2 * t
  constructor <;> nlinarith

theorem cylinderRadialBarrier_pos {r : ℝ} (hr : 0 < r) (hr3 : r < 3) :
    0 < cylinderRadialBarrier r := by
  have hl : 0 < Real.log 3 - Real.log r := sub_pos.mpr (Real.log_lt_log hr hr3)
  exact (half_pos hl).trans_le (cylinderRadialBarrier_bounds hr hr3.le).1

theorem cylinderRadialBarrier_subsolution {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    cylinderRadialBarrier r / 100 ≤
      deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r := by
  rw [cylinderRadialBarrier_radial_laplacian hr]
  have hb := (cylinderRadialBarrier_bounds hr hr3).2
  have hl := sub_nonneg.mpr (Real.log_le_log hr hr3)
  linarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.LocalLaplacian
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A local C² function admits a globally C² representative on a smaller
neighborhood. No global regularity of the original function is required. -/
theorem exists_global_contDiff_two_eq_near {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    ∃ F : E → ℝ, ∃ V : Set E, ContDiff ℝ 2 F ∧ IsOpen V ∧ x ∈ V ∧
      V ⊆ U ∧ EqOn F f V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro y hy
    apply hball
    have hy' : dist y x ≤ r / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  refine ⟨fun y => b y * f y, ball x (r / 4), ?_, isOpen_ball, mem_ball_self (by positivity),
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contDiffAt.mul ((hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_mul]
  · intro y hy
    exact hball (lt_trans (show dist y x < r / 4 from hy) (by linarith))
  · intro y hy
    dsimp only
    rw [b.one_of_mem_closedBall (show dist y x ≤ b.rIn from
      (show dist y x < r / 4 from hy).le), one_mul]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The weak upper Laplacian estimate is classical on the open domain
where the energy is C². This version does not assume smoothness across
the boundary of that domain. -/
theorem laplacian_le_of_weak_inequality_on {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  intro x hx
  obtain ⟨F, V, hF, hV, hxV, hVU, heq⟩ := exists_global_contDiff_two_eq_near hU hf hx
  have hbound : ∀ y ∈ V, Δ F y ≤ δ := laplacian_le_of_weak_inequality hF hV (by
    intro η hη hs hsV hn
    have he : (∫ y, Δ η y * F y) = ∫ y, Δ η y * f y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ V
      · rw [heq hy]
      · have hys : y ∉ tsupport η := fun h => hy (hsV h)
        have hz : Δ η y = 0 := by
          rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hys)).self_of_nhds]
          simp only [Pi.zero_def, laplacian_const, Pi.zero_apply]
        simp only [hz, zero_mul]
    rw [he]
    exact hweak η hη hs (hsV.trans hVU) hn)
  have he : F =ᶠ[𝓝 x] f := eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  simpa only [(laplacian_congr_nhds he).self_of_nhds] using hbound x hxV

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem continuous_mul_of_support_inside {a g : E → ℝ} (ha : Continuous a)
    {U : Set E} (hU : IsOpen U) (hg : ContinuousOn g U) (hs : tsupport a ⊆ U) :
    Continuous (fun x => a x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact ha.continuousAt.mul ((hg x (hs hx)).continuousAt (hU.mem_nhds (hs hx)))
  · apply (show ContinuousAt (fun _ : E => (0 : ℝ)) x from continuousAt_const).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

/-- A weak Poisson identity and a pointwise forcing bound give the desired
upper Laplacian bound for the energy. The forcing need only be continuous
on the open domain. -/
theorem laplacian_le_of_weak_forcing_on {f g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContinuousOn g U) {δ : ℝ}
    (hbound : ∀ x ∈ U, g x ≤ δ)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∫ x, Δ η x * f x) = ∫ x, η x * g x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  apply laplacian_le_of_weak_inequality_on hU hf
  intro η hη hs hsU hn
  rw [hweak η hη hs hsU]
  have hi : Integrable (fun x => η x * g x) :=
    (continuous_mul_of_support_inside hη.continuous hU hg hsU).integrable_of_hasCompactSupport
      hs.mul_right
  have hc : Integrable (fun x => η x * δ) :=
    (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
  calc
    _ ≤ ∫ x, η x * δ := integral_mono hi hc (fun x => by
      by_cases hx : x ∈ tsupport η
      · exact mul_le_mul_of_nonneg_left (hbound x (hsU hx)) (hn x)
      · have hz : η x = 0 := by
          by_contra h
          exact hx (subset_tsupport η h)
        simp only [hz, zero_mul, le_refl])
    _ = _ := by rw [integral_mul_const, mul_comm]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Dirichlet.Maximum
section

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The second derivative test in the form used by the elliptic comparison principle. -/
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith

/-- At a local maximum the genuine Fréchet Hessian is negative semidefinite. -/
theorem hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := second_deriv_nonpos_of_localMax hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h

/-- A nonnegative weighted sum of second directional derivatives. -/
def ellipticValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, a x i * ((fderiv ℝ (fderiv ℝ f) x (v x i)) (v x i))

theorem ellipticValue_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {x : E} (ha : ∀ i, 0 ≤ a x i)
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    ellipticValue a v f x ≤ 0 := by
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i)
    (hessian_nonpos_of_localMax hf hmax (v x i))

/-- Strict maximum principle on an arbitrary compact domain. -/
theorem strict_maximum_principle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 < ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)

theorem ellipticValue_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticValue a v (fun y ↦ f y + c • g y) x =
      ellipticValue a v f x + c * ellipticValue a v g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticValue
  rw [hD, hD₂]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Weak maximum principle when a strict smooth barrier exists. The usual
positive-definite elliptic case uses the squared Euclidean norm as barrier. -/
theorem maximum_principle_of_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f b : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 b)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbL : ∀ x ∈ interior K, 0 < ellipticValue a v b x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    refine strict_maximum_principle (v := v) hK (hf.add (hb.const_smul ε)) ha ?_ ?_ x hx
    · intro y hy
      rw [ellipticValue_add_smul a v hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (hbL y hy))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith

theorem hessian_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v v) = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  simp [two_smul, two_mul]

theorem ellipticValue_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (x : E) :
    ellipticValue a v (fun y : E ↦ ‖y‖ ^ 2) x = 2 * ∑ i, a x i * ‖v x i‖ ^ 2 := by
  simp only [ellipticValue, hessian_norm_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The weak elliptic maximum principle. Nonnegative coefficients and positive
trace suffice; no regularity of the coefficients is needed for this statement. -/
theorem maximum_principle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  apply maximum_principle_of_barrier hK hf (contDiff_norm_sq ℝ) ha hL ?_ hbd
  intro x hx
  rw [ellipticValue_norm_sq]
  exact mul_pos (by norm_num) (htrace x hx)

/-- Comparison for the real linearized Dirichlet operator. -/
theorem dirichlet_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v g x ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) :
    ∀ x ∈ K, f x ≤ g x := by
  have hd : ∀ x ∈ K, (fun y ↦ f y + (-1 : ℝ) • g y) x ≤ 0 := by
    apply maximum_principle hK (hf.add (hg.const_smul (-1 : ℝ))) ha htrace ?_ ?_
    · intro x hx
      rw [ellipticValue_add_smul a v hf hg]
      linarith [hL x hx]
    · intro x hx hxi
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
  intro x hx
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hd x hx

/-- Uniqueness for the linearized Dirichlet boundary-value problem. -/
theorem dirichlet_uniqueness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v f x = ellipticValue a v g x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) :
    EqOn f g K := by
  have hfg := dirichlet_comparison hK hf hg ha htrace
    (fun x hx ↦ (hL x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := dirichlet_comparison hK hg hf ha htrace
    (fun x hx ↦ (hL x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)

end OAI.Analysis.PDE.Dirichlet

end
-- OAI.Analysis.PDE.Concentration.RadialComparison
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology ContDiff

noncomputable def radialHelmholtz (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / 100

/-- The zeroth-order term gives a strict one-dimensional maximum principle,
without imposing a global smooth extension across the interval endpoints. -/
theorem radialHelmholtz_maximum {f : ℝ → ℝ} {a b : ℝ} (_ : a < b)
    (hct : ContinuousOn f (Icc a b)) (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, 0 ≤ radialHelmholtz f r) (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hct
  by_cases hzi : z ∈ Ioo a b
  · have hlocal : IsLocalMax f z := hmax.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hzi) Ioo_subset_Icc_self)
    obtain ⟨F, V, hF, hV, hzV, _, hEq⟩ :=
      exists_global_contDiff_two_eq_near isOpen_Ioo hf hzi
    have he : F =ᶠ[nhds z] f := eventuallyEq_of_mem (hV.mem_nhds hzV) hEq
    have hlocalF : IsLocalMax F z := by
      filter_upwards [he, hlocal] with y hy hfy
      rw [hy, he.self_of_nhds]
      exact hfy
    have hdd : deriv (deriv f) z ≤ 0 := by
      rw [← he.deriv.deriv_eq]
      exact OAI.Analysis.PDE.Dirichlet.second_deriv_nonpos_of_localMax hF hlocalF
    have hfirst : deriv f z = 0 := hlocal.deriv_eq_zero
    have hh := hL z hzi
    dsimp [radialHelmholtz] at hh
    rw [hfirst, zero_div, add_zero] at hh
    exact (hmax hr).trans (by linarith)
  · have hze : z = a ∨ z = b := by
      rcases hz with ⟨hza, hzb⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hzi
      rcases hzi with h | h
      · exact Or.inl (le_antisymm h hza)
      · exact Or.inr (le_antisymm hzb h)
    exact (hmax hr).trans (hze.elim (fun h => h ▸ ha) (fun h => h ▸ hb))

theorem radialHelmholtz_sub {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => f x - g x) r = radialHelmholtz f r - radialHelmholtz g r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
    ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => f x - g x) =ᶠ[nhds r] (fun x => deriv f x - deriv g x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_fun_sub (hfd x hx) (hgd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdg : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  have hdgd : DifferentiableAt ℝ (deriv g) r :=
    ((hdg r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_fun_sub hdfd hdgd]
  ring

theorem radialHelmholtz_const_mul {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (c : ℝ) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => c * f x) r = c * radialHelmholtz f r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => c * f x) =ᶠ[nhds r] (fun x => c * deriv f x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_const_mul c (hfd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_const_mul c hdfd]
  ring

theorem radialHelmholtz_comparison {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfct : ContinuousOn f (Icc a b)) (hgct : ContinuousOn g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, radialHelmholtz g r ≤ radialHelmholtz f r)
    (ha : f a ≤ g a) (hb : f b ≤ g b) : ∀ r ∈ Icc a b, f r ≤ g r := by
  have hh := radialHelmholtz_maximum hab (hfct.sub hgct) (hf.sub hg)
    (fun r hr => by
      change 0 ≤ radialHelmholtz (fun x => f x - g x) r
      rw [radialHelmholtz_sub isOpen_Ioo hf hg hr]
      exact sub_nonneg.mpr (hL r hr))
    (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  intro r hr
  exact sub_nonpos.mp (hh r hr)

/-- A nonnegative radial supersolution propagates the inner boundary value
to every fixed outer radius with only a logarithmic loss. -/
theorem radialHelmholtz_logarithmic_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha3 : a < 3) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    ∀ r ∈ Icc a 3,
      H a / cylinderRadialBarrier a * cylinderRadialBarrier r ≤ H r := by
  let c := H a / cylinderRadialBarrier a
  have hRpos := cylinderRadialBarrier_pos ha ha3
  have hc : 0 ≤ c := div_nonneg hHa hRpos.le
  have hsub : Icc a 3 ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hRc : ContinuousOn cylinderRadialBarrier (Icc a 3) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono hsub
  have hRd : ContDiffOn ℝ 2 cylinderRadialBarrier (Ioo a 3) :=
    contDiffOn_cylinderRadialBarrier.mono (Ioo_subset_Icc_self.trans hsub)
  apply radialHelmholtz_comparison ha3 (continuousOn_const.mul hRc) hct
    (contDiffOn_const.mul hRd) hH
  · intro r hr
    change radialHelmholtz H r ≤ radialHelmholtz (fun x => c * cylinderRadialBarrier x) r
    rw [radialHelmholtz_const_mul isOpen_Ioo hRd c hr]
    apply (hL r hr).trans
    apply mul_nonneg hc
    exact sub_nonneg.mpr (cylinderRadialBarrier_subsolution (ha.trans hr.1) hr.2.le)
  · change c * cylinderRadialBarrier a ≤ H a
    dsimp [c]
    rw [div_mul_cancel₀ _ hRpos.ne']
  · change c * cylinderRadialBarrier 3 ≤ H 3
    simpa only [cylinderRadialBarrier_three, mul_zero] using hH3

theorem radialHelmholtz_unit_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    H a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤ H 1 := by
  have ha3 : a < 3 := by linarith
  have hb := radialHelmholtz_logarithmic_lower ha ha3 hct hH hL hHa hH3 1
    ⟨ha1.le, by norm_num⟩
  have hRa := cylinderRadialBarrier_pos ha ha3
  have hR1 := cylinderRadialBarrier_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hlog : 0 < Real.log 3 - Real.log a := sub_pos.mpr (Real.log_lt_log ha ha3)
  have hlow : Real.log 3 / 2 ≤ cylinderRadialBarrier 1 := by
    simpa using (cylinderRadialBarrier_bounds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3)).1
  have hupper := (cylinderRadialBarrier_bounds ha ha3.le).2
  apply le_trans _ hb
  calc
    _ = H a * ((Real.log 3 / 2) / (2 * (Real.log 3 - Real.log a))) := by
      field_simp
      ; ring
    _ ≤ H a * (cylinderRadialBarrier 1 / cylinderRadialBarrier a) := by
      apply mul_le_mul_of_nonneg_left _ hHa
      exact div_le_div₀ (by positivity) hlow hRa hupper
    _ = _ := by ring

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Calculus
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)

noncomputable def cylinderAxis (i : Fin 3) : CylinderSpace :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

noncomputable def cylinderRadial (θ : ℝ) : CylinderSpace :=
  Real.cos θ • cylinderAxis 1 + Real.sin θ • cylinderAxis 2

noncomputable def cylinderAngular (θ : ℝ) : CylinderSpace :=
  -Real.sin θ • cylinderAxis 1 + Real.cos θ • cylinderAxis 2

noncomputable def cylinderPoint (t r θ : ℝ) : CylinderSpace :=
  t • cylinderAxis 0 + r • cylinderRadial θ

theorem hasDerivAt_cylinderRadial (θ : ℝ) :
    HasDerivAt cylinderRadial (cylinderAngular θ) θ := by
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

theorem hasDerivAt_cylinderAngular (θ : ℝ) :
    HasDerivAt cylinderAngular (-cylinderRadial θ) θ := by
  convert (((Real.hasDerivAt_sin θ).neg).smul_const (cylinderAxis 1)).add
    ((Real.hasDerivAt_cos θ).smul_const (cylinderAxis 2)) using 1 <;> try rfl
  simp [cylinderRadial, neg_smul, add_comm]

theorem hasDerivAt_cylinderPoint_time (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint s r θ) (cylinderAxis 0) t := by
  simpa [cylinderPoint] using ((hasDerivAt_id t).smul_const (cylinderAxis 0)).add_const (r • cylinderRadial θ)

theorem hasDerivAt_cylinderPoint_radius (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t s θ) (cylinderRadial θ) r := by
  simpa [cylinderPoint] using ((hasDerivAt_id r).smul_const (cylinderRadial θ)).const_add (t • cylinderAxis 0)

theorem hasDerivAt_cylinderPoint_angle (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t r s) (r • cylinderAngular θ) θ := by
  exact ((hasDerivAt_cylinderRadial θ).const_smul r).const_add _

theorem cylinderPoint_add_two_pi (t r θ : ℝ) :
    cylinderPoint t r (θ + 2 * Real.pi) = cylinderPoint t r θ := by
  simp [cylinderPoint, cylinderRadial]

theorem cylinderAngular_add_two_pi (θ : ℝ) :
    cylinderAngular (θ + 2 * Real.pi) = cylinderAngular θ := by
  simp [cylinderAngular]

theorem contDiff_cylinderPoint :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) := by
  exact (contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul
      ((((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const))))

section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for a second derivative along a curve, with its acceleration
kept explicit. -/
theorem second_deriv_along_curve {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {γ v : ℝ → E} (hγ : ∀ s, HasDerivAt γ (v s) s) {s : ℝ} {a : E}
    (hv : HasDerivAt v a s) :
    deriv (deriv (fun s => f (γ s))) s =
      (fderiv ℝ (fderiv ℝ f) (γ s) (v s)) (v s) + fderiv ℝ f (γ s) a := by
  have he : deriv (fun s => f (γ s)) = fun s => fderiv ℝ f (γ s) (v s) := by
    funext t
    exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [he]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (((hdf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hγ s)).clm_apply hv).deriv

end Curve

theorem cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderRadial θ)) (cylinderRadial θ) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_radius t s θ)
    (hasDerivAt_const r (cylinderRadial θ))

theorem cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint s r θ))) t =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAxis 0)) (cylinderAxis 0) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_time s r θ)
    (hasDerivAt_const t (cylinderAxis 0))

theorem cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t r s))) θ =
      r ^ 2 * ((fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAngular θ)) (cylinderAngular θ)) -
        r * fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  rw [second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_angle t r s)
    ((hasDerivAt_cylinderAngular θ).const_smul r)]
  simp only [map_smul, map_neg, smul_apply, smul_eq_mul]
  ring

theorem cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (fun s => f (cylinderPoint t s θ)) r =
      fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt r
    (hasDerivAt_cylinderPoint_radius t r θ)).deriv

theorem cylinder_hessian_rotation (B : CylinderSpace →L[ℝ] CylinderSpace →L[ℝ] ℝ) (θ : ℝ) :
    B (cylinderRadial θ) (cylinderRadial θ) + B (cylinderAngular θ) (cylinderAngular θ) =
      B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2) := by
  simp only [cylinderRadial, cylinderAngular, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
      (B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2)) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem cylinder_laplacian_identity {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  rw [cylinder_second_radius hf, cylinder_first_radius hf, cylinder_second_angle hf,
    cylinder_second_time hf]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.sum_univ_three]
  have he := cylinder_hessian_rotation (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ)) θ
  dsimp [cylinderAxis] at he ⊢
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * r ^ 2) he]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.LocalCalculus
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem cylinder_laplacian_identity_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (t r θ : ℝ) (hr : r ≠ 0)
    (hp : cylinderPoint t r θ ∈ U) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  obtain ⟨F, V, hF, hV, hpV, _, hEq⟩ := exists_global_contDiff_two_eq_near hU hf hp
  have he : F =ᶠ[nhds (cylinderPoint t r θ)] f := eventuallyEq_of_mem (hV.mem_nhds hpV) hEq
  have her := he.comp_tendsto (hasDerivAt_cylinderPoint_radius t r θ).continuousAt
  have hea := he.comp_tendsto (hasDerivAt_cylinderPoint_angle t r θ).continuousAt
  have het := he.comp_tendsto (hasDerivAt_cylinderPoint_time t r θ).continuousAt
  simp only [Function.comp_def] at her hea het
  have h := cylinder_laplacian_identity hF t r θ hr
  rw [her.deriv.deriv_eq, her.deriv_eq, hea.deriv.deriv_eq, het.deriv.deriv_eq,
    (laplacian_congr_nhds he).self_of_nhds] at h
  exact h

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.Calculus.Quaternion.Bochner
section

/-! A generic dominated-differentiation lemma, independent of matrix norm instances. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

theorem integral_fderiv_linear_zero
    {E F Z α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace α]
    {μ : Measure α} (A : E → α → F) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (A y) μ) (hA : Integrable (A x) μ)
    (hDmeas : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => A y t) x) μ)
    (hD : ∀ᵐ t ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z => A z t) y)
    (hDbound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖fderiv ℝ (fun z => A z t) y‖ ≤ bound t)
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hA hDmeas
    hDbound hbound (hD.mono fun _ ht y hy => (ht y hy).hasFDerivAt)
  have hDint : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ :=
    hbound.mono' hDmeas (hDbound.mono fun _ ht => ht x (mem_of_mem_nhds hs))
  rw [hDiff.fderiv, ← L.integral_comp_comm hDint]
  simpa using integral_congr_ae hzero

end OAI.Analysis.Calculus.Quaternion

end
-- OAI.Analysis.Calculus.Quaternion.CompactAverage
section

/-! Differentiation of averages over a compact parameter space. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuous_section_of_continuousOn {O : Set E} (A : E → α → F)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ)) {x : E} (hx : x ∈ O) :
    Continuous (A x) := by
  rw [← continuousOn_univ]
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, Set.mem_univ _⟩)

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y) :
    HasFDerivAt (fun y => ∫ t, A y t ∂μ) (∫ t, fderiv ℝ (fun y => A y t) x ∂μ) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall x ε).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDf.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
  have hAc (y : E) (hy : y ∈ O) : Continuous (A y) :=
    continuous_section_of_continuousOn A hA hy
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hAi : Integrable (A x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hAc x hx).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (fun z => A z t) y)
    (Metric.closedBall_mem_nhds x hε) ?_ hAi hDc.aestronglyMeasurable
      (bound := fun _ => C) ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hAc y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y, t) ⟨hy, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => (hD y (hsub hy) t).hasFDerivAt

theorem integral_fderiv_linear_zero_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_compact ho A hx hA hDf hD (μ := μ)
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hDi : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hDc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  rw [hDiff.fderiv, ← L.integral_comp_comm hDi]
  simpa using integral_congr_ae hzero

end OAI.Analysis.Calculus.Quaternion

end
-- OAI.Analysis.Calculus.Quaternion.CompactSmooth
section

/-! Smoothness of finite compact averages of translates on an invariant open set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped ContDiff Topology
universe u v
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t, f (y + s t) ∂μ)
      (∫ t, fderiv ℝ f (x + s t) ∂μ) x := by
  have hft (y : E) (hy : y ∈ O) (t : α) :
      HasFDerivAt (fun z => f (z + s t)) (fderiv ℝ f (y + s t)) y := by
    have hd := (hf.differentiableOn (by simp) _ (hO y hy t)).differentiableAt
      (ho.mem_nhds (hO y hy t))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (s t))
  have hcont : ContinuousOn (fun p : E × α => f (p.1 + s p.2)) (O ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun z => f (z + s p.2)) p.1) (O ×ˢ Set.univ) := by
    apply ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)).congr
    intro p hp
    exact (hft p.1 hp.1 p.2).fderiv
  have h := hasFDerivAt_integral_compact ho (fun y t => f (y + s t)) hx hcont hdcont
    (fun y hy t => (hft y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y + s t)) x) =
      (fun t => fderiv ℝ f (x + s t)) := funext fun t => (hft x hx t).fderiv
  rw [he] at h
  exact h

theorem contDiffOn_integral_translate_nat (n : ℕ) {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y + s t) ∂μ) O := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y + s t) ∂μ) O :=
      fun x hx => (hasFDerivAt_integral_translate ho f hf s hs hO hx).differentiableAt.differentiableWithinAt
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf |>.2
    have hid := ih (fderiv ℝ f) hdf
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).fderiv

theorem contDiffOn_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y + s t) ∂μ) O := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_translate_nat n ho f hf s hs hO

end OAI.Analysis.Calculus.Quaternion

end
-- OAI.Analysis.PDE.Green.ParametricIntegral
section

/-! Smooth parameter dependence of a compact integral over a fixed domain.
The integrand need only be smooth on an open neighborhood of the parameterized
compact set, which is essential for the rational physical fiber coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped ContDiff Topology

universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

def partialFirstDerivative (f : E × A → F) (p : E × A) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)

omit [ProperSpace E] [CompleteSpace F] in
theorem contDiffOn_partialFirstDerivative {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (partialFirstDerivative f) Ω := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_comp contDiffOn_const

omit [ProperSpace E] [CompleteSpace F] in
theorem hasFDerivAt_first_section {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (x : E) (a : A) (hxa : (x, a) ∈ Ω) :
    HasFDerivAt (fun y => f (y, a)) (partialFirstDerivative f (x, a)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, a)) (ContinuousLinearMap.inl ℝ E A) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E A).hasFDerivAt (x := x)).add_const ((0 : E), a)
  exact ((hf.differentiableOn (by simp) _ hxa).differentiableAt
    (hΩ.mem_nhds hxa)).hasFDerivAt.comp x hpair

omit [CompleteSpace F] in
theorem hasFDerivAt_compact_parametric_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (f : E × A → F)
    (hf : ContDiffOn ℝ ∞ f Ω) (s : α → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, f (y, s t) ∂μ)
      (∫ t, partialFirstDerivative f (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × α => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : Set.MapsTo (fun p : E × α => (p.1, s p.2)) (U ×ˢ Set.univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × α => f (p.1, s p.2)) (U ×ˢ Set.univ) :=
    hf.continuousOn.comp hmap.continuousOn hmaps
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun y => f (y, s p.2)) p.1) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_partialFirstDerivative hΩ hf).continuousOn.comp
      hmap.continuousOn hmaps).congr
    intro p hp
    exact (hasFDerivAt_first_section hΩ hf p.1 (s p.2) (hdom p.1 hp.1 p.2)).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => f (y, s t)) hx hcont hdcont
    (fun y hy t => (hasFDerivAt_first_section hΩ hf y (s t) (hdom y hy t)).differentiableAt)
    (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y, s t)) x) =
      (fun t => partialFirstDerivative f (x, s t)) := funext fun t =>
    (hasFDerivAt_first_section hΩ hf x (s t) (hdom x hx t)).fderiv
  rw [he] at h
  exact h

theorem contDiffOn_compact_parametric_integral_nat (n : ℕ)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (partialFirstDerivative f) (contDiffOn_partialFirstDerivative hΩ hf)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).fderiv

theorem contDiffOn_compact_parametric_integral
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_compact_parametric_integral_nat n hU hΩ f hf s hs hdom

end OAI.Analysis.PDE.Green

end
-- OAI.Analysis.PDE.Green.ParametricSet
section

/-! Smooth set integrals over a measurable subset of a fixed compact set.
No null-boundary assumption or artificial extension across the compact set is
required: its interior measure is pulled back to the compact subtype. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory
open scoped ContDiff Topology

universe u
variable {E A F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiffOn_compact_setIntegral (μ : Measure A) {K S : Set A}
    (hK : IsCompact K) (_ : MeasurableSet S) (hSK : S ⊆ K) (hμK : μ K < ⊤)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hdom : ∀ x ∈ U, ∀ t ∈ K, (x, t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in S, f (x, t) ∂μ) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (measure_mono hSK).trans_lt hμK⟩
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hh := contDiffOn_compact_parametric_integral (μ := ν) hU hΩ f hf
    (fun t : K => (t : A)) continuous_subtype_val (fun x hx t => hdom x hx t t.property)
  have he : (fun x => ∫ t : K, f (x, (t : A)) ∂ν) =
      (fun x => ∫ t in S, f (x, t) ∂μ) := by
    funext x
    have h := integral_subtype_comap (μ := μ.restrict S) hK.isClosed.measurableSet
      (fun t : A => f (x, t))
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet,
      inter_eq_right.mpr hSK] using! h
  rw [he] at hh
  exact hh

end OAI.Analysis.PDE.Green

end
-- OAI.Analysis.PDE.Concentration.IntervalAverage
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set OAI.Analysis.PDE.Green
open scoped ContDiff Topology

section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiff_intervalAverage {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, f (x, t)) := by
  have hh := OAI.Analysis.PDE.Green.contDiffOn_compact_setIntegral volume (K := Icc a b) (S := Ioc a b)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by simp)
    isOpen_univ isOpen_univ f hf.contDiffOn (fun _ _ _ _ => mem_univ _)
  simp only [← intervalIntegral.integral_of_le hab] at hh
  exact contDiffOn_univ.mp hh

end Smooth

theorem deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, f (x, t)) x =
      ∫ t in a..b, deriv (fun y => f (y, t)) x := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure K := (volume.restrict (Ioc a b)).comap Subtype.val
  have hh := OAI.Analysis.PDE.Green.hasFDerivAt_compact_parametric_integral (μ := ν) isOpen_univ isOpen_univ
    f hf.contDiffOn (fun t : K => (t : ℝ)) continuous_subtype_val
    (fun _ _ _ => mem_univ _) (mem_univ x)
  have hint (g : ℝ → ℝ) : (∫ t : K, g t ∂ν) = ∫ t in a..b, g t := by
    have h := integral_subtype_comap (s := Icc a b) (μ := volume.restrict (Ioc a b))
      measurableSet_Icc g
    simpa only [ν, K, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_right.mpr Ioc_subset_Icc_self, intervalIntegral.integral_of_le hab] using! h
  have he : (fun y => ∫ t : K, f (y, t) ∂ν) = (fun y => ∫ t in a..b, f (y, t)) := by
    funext y
    exact hint (fun t => f (y, t))
  rw [he] at hh
  rw [hh.hasDerivAt.deriv]
  have hd : Continuous (fun t : K => OAI.Analysis.PDE.Green.partialFirstDerivative f (x, t)) := by
    exact ((contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).continuous).comp
      (continuous_const.prodMk continuous_subtype_val)
  rw [ContinuousLinearMap.integral_apply
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [] with t
  exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn x t (mem_univ _)).hasDerivAt.deriv.symm

theorem contDiff_firstPartial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have he : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
      (fun p => OAI.Analysis.PDE.Green.partialFirstDerivative f p 1) := by
    funext p
    exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn p.1 p.2 (mem_univ _)).hasDerivAt.deriv
  rw [he]
  exact (contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).clm_apply contDiff_const

theorem continuous_firstPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (fun y => f (y, t)) x) :=
  (contDiff_firstPartial hf).continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_secondPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (deriv (fun y => f (y, t))) x) :=
  (contDiff_firstPartial (contDiff_firstPartial hf)).continuous.comp (continuous_const.prodMk continuous_id)

theorem second_deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, f (x, t))) x =
      ∫ t in a..b, deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, f (x, t)) =
      (fun x => ∫ t in a..b, deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_intervalAverage hf hab x
  rw [he, deriv_intervalAverage (contDiff_firstPartial hf) hab]

theorem deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, w t * f (x, t)) x =
      ∫ t in a..b, w t * deriv (fun y => f (y, t)) x := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w p.2 * f p) :=
    (hw.comp contDiff_snd).mul hf
  rw [deriv_intervalAverage hF hab]
  apply intervalIntegral.integral_congr
  intro t _
  exact deriv_const_mul (w t)
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)

theorem second_deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, w t * f (x, t))) x =
      ∫ t in a..b, w t * deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, w t * f (x, t)) =
      (fun x => ∫ t in a..b, w t * deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_weighted_intervalAverage hf hw hab x
  rw [he, deriv_weighted_intervalAverage (contDiff_firstPartial hf) hw hab]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.AngularAverage
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

noncomputable def cylinderAngularAverage (f : CylinderSpace → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (cylinderPoint t r θ)

theorem contDiff_cylinderAngularAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.1 p.2) := by
  apply contDiff_intervalAverage (f := fun p : (ℝ × ℝ) × ℝ => f (cylinderPoint p.1.1 p.1.2 p.2))
    (a := 0) (b := 2 * Real.pi) _ (by positivity)
  exact hf.comp (contDiff_cylinderPoint.comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

theorem contDiff_cylinder_radius_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint t p.1 p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_const.prodMk contDiff_id))

theorem contDiff_cylinder_time_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint p.1 r p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

theorem cylinder_integral_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t r s))) θ) = 0 := by
  let g : ℝ → ℝ := fun θ => f (cylinderPoint t r θ)
  have hg : ContDiff ℝ ∞ g := (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hgdd : Continuous (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hgd).2.continuous
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ) = 0
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => hgd.differentiable (by simp) _) (hgdd.intervalIntegrable _ _)]
  have hd (θ : ℝ) : deriv g θ = fderiv ℝ f (cylinderPoint t r θ) (r • cylinderAngular θ) :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_cylinderPoint_angle t r θ)).deriv
  rw [hd, hd]
  have he := cylinderPoint_add_two_pi t r 0
  have ha := cylinderAngular_add_two_pi 0
  simp only [zero_add] at he ha
  rw [he, ha, sub_self]

theorem cylinderAngularAverage_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (fun s => cylinderAngularAverage f t s) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r :=
  deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

theorem cylinderAngularAverage_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f t s)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r :=
  second_deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

theorem cylinderAngularAverage_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t :=
  second_deriv_intervalAverage (contDiff_cylinder_time_angle hf r) (by positivity) t

private theorem integral_four_sum {A B C D : ℝ → ℝ} {a b : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    (∫ x in a..b, A x + B x + C x + D x) =
      (∫ x in a..b, A x) + (∫ x in a..b, B x) +
        (∫ x in a..b, C x) + (∫ x in a..b, D x) := by
  have hAB : Continuous (fun x => A x + B x) := hA.add hB
  have hABC : Continuous (fun x => A x + B x + C x) := hAB.add hC
  rw [intervalIntegral.integral_add (hABC.intervalIntegrable a b) (hD.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hAB.intervalIntegrable a b) (hC.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable a b) (hB.intervalIntegrable a b)]

theorem continuous_cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (fun s => f (cylinderPoint t s θ)) r) :=
  continuous_firstPartial_slice (contDiff_cylinder_radius_angle hf t) r

theorem continuous_cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint t s θ))) r) :=
  continuous_secondPartial_slice (contDiff_cylinder_radius_angle hf t) r

theorem continuous_cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint s r θ))) t) :=
  continuous_secondPartial_slice (contDiff_cylinder_time_angle hf r) t

theorem continuous_cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (deriv (deriv (fun θ => f (cylinderPoint t r θ)))) := by
  have hang : ContDiff ℝ ∞ (fun θ => f (cylinderPoint t r θ)) :=
    (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hang).2).2.continuous

private theorem integrated_cylinder_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r) / r +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  have hrad1 := continuous_cylinder_first_radius hf t r
  have hrad2 := continuous_cylinder_second_radius hf t r
  have htime2 := continuous_cylinder_second_time hf t r
  have hang2 := continuous_cylinder_second_angle hf t r
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
        deriv (fun s => f (cylinderPoint t s θ)) r / r +
        deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
        deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) :=
    intervalIntegral.integral_congr (fun θ _ => cylinder_laplacian_identity
      (hf.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)) t r θ hr)
  rw [integral_four_sum hrad2 (hrad1.div_const r) (hang2.div_const (r ^ 2)) htime2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    cylinder_integral_second_angle hf, zero_div, add_zero] at he
  exact he

/-- Exact angular averaging of the three-dimensional Laplacian. -/
theorem cylinderAngularAverage_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
      deriv (fun s => cylinderAngularAverage f t s) r / r +
      deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  rw [cylinderAngularAverage_second_radius hf, cylinderAngularAverage_first_radius hf,
    cylinderAngularAverage_second_time hf]
  exact integrated_cylinder_laplacian hf t r hr

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Coordinates
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

noncomputable def cylinderCartesianEquiv : CylinderSpace ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

theorem cylinderCartesianEquiv_apply (x : CylinderSpace) :
    cylinderCartesianEquiv x = (x 0, x 1, x 2) := by
  rfl

theorem cylinderCartesianEquiv_point (t r θ : ℝ) :
    cylinderCartesianEquiv (cylinderPoint t r θ) = (t, r * Real.cos θ, r * Real.sin θ) := by
  rw [cylinderCartesianEquiv_apply]
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]

theorem cylinderCartesianEquiv_measurePreserving : MeasurePreserving cylinderCartesianEquiv := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact h3.comp (h2.comp h1)

theorem cylinderAngularAverage_eq_centered (f : CylinderSpace → ℝ) (t r : ℝ) :
    cylinderAngularAverage f t r = ∫ θ in (-Real.pi)..Real.pi, f (cylinderPoint t r θ) := by
  have hp : Function.Periodic (fun θ => f (cylinderPoint t r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [cylinderPoint_add_two_pi]
  have he := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [zero_add, he', cylinderAngularAverage] using he

theorem cylinderCartesianEquiv_symm_apply (p : ℝ × ℝ × ℝ) :
    cylinderCartesianEquiv.symm p = p.1 • cylinderAxis 0 +
      p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2 := by
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_apply, cylinderAxis, EuclideanSpace.basisFun_apply]

theorem continuous_cylinderCartesianEquiv_symm : Continuous cylinderCartesianEquiv.symm := by
  simp_rw [show (fun p => cylinderCartesianEquiv.symm p) =
      (fun p : ℝ × ℝ × ℝ => p.1 • cylinderAxis 0 + p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2) by
    funext p; exact cylinderCartesianEquiv_symm_apply p]
  fun_prop

noncomputable def cylinderComplexEquiv : CylinderSpace ≃ᵐ ℝ × ℂ :=
  cylinderCartesianEquiv.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd.symm)

theorem cylinderComplexEquiv_apply (x : CylinderSpace) :
    cylinderComplexEquiv x = (x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · change x 1 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).re
      simp
    · change x 2 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).im
      simp

theorem cylinderComplexEquiv_measurePreserving : MeasurePreserving cylinderComplexEquiv :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_real_prod.symm).comp
    cylinderCartesianEquiv_measurePreserving

theorem cylinderComplexEquiv_symm_apply (t : ℝ) (z : ℂ) :
    cylinderComplexEquiv.symm (t, z) = cylinderCartesianEquiv.symm (t, z.re, z.im) := rfl

theorem continuous_cylinderComplexEquiv_symm : Continuous cylinderComplexEquiv.symm :=
  continuous_cylinderCartesianEquiv_symm.comp
    (continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd)))

theorem cylinderComplexEquiv_symm_polar (t r θ : ℝ) :
    cylinderComplexEquiv.symm (t, Complex.polarCoord.symm (r, θ)) = cylinderPoint t r θ := by
  rw [cylinderComplexEquiv_symm_apply]
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_point, Complex.polarCoord_symm_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem cylinderComplexEquiv_point (t r θ : ℝ) :
    cylinderComplexEquiv (cylinderPoint t r θ) = (t, Complex.polarCoord.symm (r, θ)) := by
  rw [← cylinderComplexEquiv_symm_polar t r θ, MeasurableEquiv.apply_symm_apply]

theorem cylinderComplexCoordinate_dist_le (x y : CylinderSpace) :
    dist (cylinderComplexEquiv x).2 (cylinderComplexEquiv y).2 ≤ 2 * dist x y := by
  have h := Complex.norm_le_abs_re_add_abs_im ((cylinderComplexEquiv x).2 - (cylinderComplexEquiv y).2)
  have h1 := PiLp.norm_apply_le (x - y) (1 : Fin 3)
  have h2 := PiLp.norm_apply_le (x - y) (2 : Fin 3)
  simp only [cylinderComplexEquiv_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
    add_zero, zero_add, mul_one, PiLp.sub_apply, Real.norm_eq_abs] at h h1 h2
  rw [dist_eq_norm, dist_eq_norm, cylinderComplexEquiv_apply, cylinderComplexEquiv_apply]
  linarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Separable
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

noncomputable def cylinderAxisComplement : Set CylinderSpace :=
  {x | (cylinderComplexEquiv x).2 ≠ 0}

theorem contDiff_cylinderComplexCoordinate : ContDiff ℝ ∞ (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  have h₁ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

theorem isOpen_cylinderAxisComplement : IsOpen cylinderAxisComplement :=
  isOpen_ne_fun contDiff_cylinderComplexCoordinate.continuous continuous_const

noncomputable def cylinderSeparable (w S : ℝ → ℝ) (x : CylinderSpace) : ℝ :=
  w (x 0) * S ‖(cylinderComplexEquiv x).2‖

theorem contDiffOn_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) :
    ContDiffOn ℝ ∞ (cylinderSeparable w S) cylinderAxisComplement := by
  intro x hx
  have hz : (cylinderComplexEquiv x).2 ≠ 0 := hx
  have hn : ContDiffAt ℝ ∞ (fun y => ‖(cylinderComplexEquiv y).2‖) x :=
    ContDiffAt.norm (𝕜 := ℝ) contDiff_cylinderComplexCoordinate.contDiffAt hz
  have hSc : ContDiffAt ℝ ∞ S ‖(cylinderComplexEquiv x).2‖ :=
    (hS _ (norm_pos_iff.mpr hz)).contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hz))
  have ht : ContDiff ℝ ∞ (fun y : CylinderSpace => y 0) := by fun_prop
  exact ((hw.contDiffAt.comp x ht.contDiffAt).mul (hSc.comp x hn)).contDiffWithinAt

theorem cylinderSeparable_apply (w S : ℝ → ℝ) (t r θ : ℝ) (hr : 0 ≤ r) :
    cylinderSeparable w S (cylinderPoint t r θ) = w t * S r := by
  have ht : (cylinderPoint t r θ) 0 = t := by
    simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
  simp only [cylinderSeparable, ht, cylinderComplexEquiv_point, Complex.norm_polarCoord_symm,
    abs_of_nonneg hr]

theorem laplacian_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) (t r θ : ℝ) (hr : 0 < r) :
    Δ (cylinderSeparable w S) (cylinderPoint t r θ) =
      w t * (deriv (deriv S) r + deriv S r / r) + deriv (deriv w) t * S r := by
  have hp : cylinderPoint t r θ ∈ cylinderAxisComplement := by
    change (cylinderComplexEquiv (cylinderPoint t r θ)).2 ≠ 0
    apply norm_pos_iff.mp
    simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_pos hr] using hr
  have h := cylinder_laplacian_identity_on isOpen_cylinderAxisComplement
    ((contDiffOn_cylinderSeparable hw hS).of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)) t r θ hr.ne' hp
  have her : (fun s => cylinderSeparable w S (cylinderPoint t s θ)) =ᶠ[nhds r]
      (fun s => w t * S s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact cylinderSeparable_apply w S t s θ hs.le
  have hea : (fun s => cylinderSeparable w S (cylinderPoint t r s)) = (fun _ => w t * S r) :=
    funext (fun s => cylinderSeparable_apply w S t r s hr.le)
  have het : (fun s => cylinderSeparable w S (cylinderPoint s r θ)) = (fun s => w s * S r) :=
    funext (fun s => cylinderSeparable_apply w S s r θ hr.le)
  rw [her.deriv.deriv_eq, her.deriv_eq, hea, het] at h
  simp only [deriv_const_mul_field', deriv_const_mul_field, deriv_mul_const_field',
    deriv_mul_const_field, deriv_const] at h
  rw [← h]
  ring

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.EscapeBarrier
section

namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff

/-- The inner-to-outer logarithmic barrier, with a quadratic correction
that absorbs the finite-time Dirichlet eigenvalue. -/
noncomputable def cylinderEscapeBarrier (ρ r : ℝ) : ℝ :=
  Real.log r - Real.log ρ + (-Real.log ρ) * (r ^ 2 - ρ ^ 2)

noncomputable def cylinderEscapeBarrierDeriv (ρ r : ℝ) : ℝ :=
  1 / r + 2 * (-Real.log ρ) * r

theorem contDiffOn_cylinderEscapeBarrier (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeBarrier ρ) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact (hl.sub contDiffOn_const).add
    (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const))

theorem hasDerivAt_cylinderEscapeBarrier (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrier ρ) (cylinderEscapeBarrierDeriv ρ r) r := by
  convert ((Real.hasDerivAt_log hr.ne').sub_const (Real.log ρ)).add
    ((((hasDerivAt_id r).pow 2).sub_const (ρ ^ 2)).const_mul (-Real.log ρ)) using 1 <;> try rfl
  simp [cylinderEscapeBarrierDeriv, one_div] <;> ring

theorem hasDerivAt_cylinderEscapeBarrierDeriv (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrierDeriv ρ) (-1 / r ^ 2 + 2 * (-Real.log ρ)) r := by
  convert ((hasDerivAt_id r).inv hr.ne').add
    ((hasDerivAt_id r).const_mul (2 * (-Real.log ρ))) using 1 <;> try rfl
  · funext x
    simp [cylinderEscapeBarrierDeriv, one_div]
  · simp

theorem cylinderEscapeBarrier_radial_laplacian (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r =
      4 * (-Real.log ρ) := by
  have he : deriv (cylinderEscapeBarrier ρ) =ᶠ[nhds r] cylinderEscapeBarrierDeriv ρ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderEscapeBarrier ρ hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderEscapeBarrierDeriv ρ hr).deriv,
    (hasDerivAt_cylinderEscapeBarrier ρ hr).deriv]
  dsimp [cylinderEscapeBarrierDeriv]
  field_simp
  ring

@[simp] theorem cylinderEscapeBarrier_inner (ρ : ℝ) : cylinderEscapeBarrier ρ ρ = 0 := by
  simp [cylinderEscapeBarrier]

theorem cylinderEscapeBarrier_bounds {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    0 ≤ cylinderEscapeBarrier ρ r ∧ cylinderEscapeBarrier ρ r ≤ 2 * (-Real.log ρ) := by
  have hr := hρ.trans_le hρr
  have hρ1 := hρr.trans hr1
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)
  have hloglo := Real.log_le_log hρ hρr
  have hloghi := Real.log_nonpos hr.le hr1
  have hsq : 0 ≤ r ^ 2 - ρ ^ 2 := by nlinarith
  have hsq1 : r ^ 2 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hlo := mul_nonneg hL hsq
  have hhi := mul_le_mul_of_nonneg_left hsq1 hL
  dsimp [cylinderEscapeBarrier]
  constructor <;> nlinarith

theorem cylinderEscapeBarrier_subsolution {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    cylinderEscapeBarrier ρ r / 100 ≤
      deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r := by
  rw [cylinderEscapeBarrier_radial_laplacian ρ (hρ.trans_le hρr)]
  have hb := (cylinderEscapeBarrier_bounds hρ hρr hr1).2
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le (hρr.trans hr1))
  linarith

theorem cylinderEscapeBarrier_outer_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < cylinderEscapeBarrier ρ 1 := by
  have hL : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  simp only [cylinderEscapeBarrier, Real.log_one, zero_sub, one_pow]
  exact add_pos_of_pos_of_nonneg hL (mul_nonneg hL.le hsq)

theorem cylinderEscapeBarrier_double_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 ≤ cylinderEscapeBarrier ρ (2 * ρ) := by
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hsq : 0 ≤ (2 * ρ) ^ 2 - ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  rw [cylinderEscapeBarrier, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne']
  nlinarith [mul_nonneg hL hsq]

theorem cylinderEscapeBarrier_ratio_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 / (2 * (-Real.log ρ)) ≤ cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1 := by
  exact div_le_div₀ ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
    (cylinderEscapeBarrier_double_lower hρ hρ1)) (cylinderEscapeBarrier_double_lower hρ hρ1)
    (cylinderEscapeBarrier_outer_pos hρ hρ1) (cylinderEscapeBarrier_bounds hρ hρ1.le le_rfl).2

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.TimeWeight
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff

noncomputable def cylinderTimeWeight (t : ℝ) : ℝ := Real.cos (t / 10)
noncomputable def cylinderTimeWeightDeriv (t : ℝ) : ℝ := -Real.sin (t / 10) / 10
noncomputable def cylinderTimeEnd : ℝ := 5 * Real.pi

theorem contDiff_cylinderTimeWeight : ContDiff ℝ ∞ cylinderTimeWeight :=
  Real.contDiff_cos.comp (contDiff_id.div_const 10)

theorem contDiff_cylinderTimeWeightDeriv : ContDiff ℝ ∞ cylinderTimeWeightDeriv :=
  ((Real.contDiff_sin.comp (contDiff_id.div_const 10)).neg).div_const 10

theorem hasDerivAt_cylinderTimeWeight (t : ℝ) :
    HasDerivAt cylinderTimeWeight (cylinderTimeWeightDeriv t) t := by
  convert ((Real.hasDerivAt_cos (t / 10)).comp t ((hasDerivAt_id t).div_const 10)) using 1 <;> try rfl
  dsimp [cylinderTimeWeightDeriv]; ring

theorem hasDerivAt_cylinderTimeWeightDeriv (t : ℝ) :
    HasDerivAt cylinderTimeWeightDeriv (-cylinderTimeWeight t / 100) t := by
  convert (((Real.hasDerivAt_sin (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).neg).div_const 10 using 1 <;> try rfl
  dsimp [cylinderTimeWeight]; ring

theorem cylinderTimeWeight_end :
    cylinderTimeWeight cylinderTimeEnd = 0 ∧ cylinderTimeWeight (-cylinderTimeEnd) = 0 := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeight, neg_div, h]

theorem cylinderTimeWeightDeriv_end :
    cylinderTimeWeightDeriv cylinderTimeEnd = -(1 / 10 : ℝ) ∧
      cylinderTimeWeightDeriv (-cylinderTimeEnd) = (1 / 10 : ℝ) := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeightDeriv, neg_div, h]

theorem cylinderTimeWeight_nonneg {t : ℝ}
    (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) : 0 ≤ cylinderTimeWeight t := by
  apply Real.cos_nonneg_of_mem_Icc
  dsimp [cylinderTimeEnd] at ht
  constructor <;> linarith [ht.1, ht.2]

/-- Exact integration by parts. Nonnegativity at the two time faces leaves
the desired favorable sign in the radial differential inequality. -/
theorem cylinderTimeWeight_second_deriv_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
      cylinderTimeWeight t * deriv (deriv g) t) =
      (g cylinderTimeEnd + g (-cylinderTimeEnd)) / 10 -
        (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 := by
  have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1) |>.mp hg).2.2
  have hgdd : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv (n := 0) |>.mp hgd).2.2.continuous
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeight.continuous.continuousOn hgd.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeight t)
    (fun t _ => (hgd.differentiable (by norm_num) t).hasDerivAt)
    (contDiff_cylinderTimeWeightDeriv.continuous.intervalIntegrable _ _)
    (hgdd.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeightDeriv.continuous.continuousOn hg.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeightDeriv t)
    (fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt)
    (((contDiff_cylinderTimeWeight.continuous.neg).div_const 100).intervalIntegrable _ _)
    (hgd.continuous.intervalIntegrable _ _)
  rw [h1, h2, cylinderTimeWeight_end.1, cylinderTimeWeight_end.2,
    cylinderTimeWeightDeriv_end.1, cylinderTimeWeightDeriv_end.2]
  have he : (fun t => -cylinderTimeWeight t / 100 * g t) =
      (fun t => (-1 / 100 : ℝ) * (cylinderTimeWeight t * g t)) := by funext t; ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

theorem cylinderTimeWeight_second_deriv_lower {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hleft : 0 ≤ g (-cylinderTimeEnd)) (hright : 0 ≤ g cylinderTimeEnd) :
    -(∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv g) t := by
  rw [cylinderTimeWeight_second_deriv_integral hg]
  linarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.PolarIntegral
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter

theorem complex_annulus_integral {f : ℂ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, f z) =
      ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
  classical
  let A : Set ℂ := {z | ‖z‖ ∈ Icc a b}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b}
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (Complex.polarCoord.symm p)
  have hAm : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  have hTm : MeasurableSet T := measurableSet_Icc.preimage measurable_fst
  have hg : Continuous g := by
    apply continuous_fst.mul
    apply hf.comp
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpull : (fun p : ℝ × ℝ => p.1 • A.indicator f (Complex.polarCoord.symm p)) =ᵐ[
      volume.restrict polarCoord.target] T.indicator g := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hpos : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ A ↔ p ∈ T := by
      simp only [A, T, Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hpos]
    by_cases hpt : p ∈ T
    · simp only [indicator_of_mem hpt, indicator_of_mem (he.mpr hpt), smul_eq_mul, g]
    · simp only [indicator_of_notMem hpt, indicator_of_notMem (mt he.mp hpt), smul_zero]
  have hset : polarCoord.target ∩ T = Icc a b ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    change ((0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ∧ p.1 ∈ Icc a b) ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨ha.trans_le h.1.1, h.2⟩, h.1⟩
  have hgi : IntegrableOn g (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ioo_subset_Icc_self)
  calc
    _ = ∫ z, A.indicator f z := (integral_indicator hAm).symm
    _ = ∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, T.indicator g p := integral_congr_ae hpull
    _ = ∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi, g p := by
      rw [setIntegral_indicator hTm, hset]
    _ = ∫ r in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi, g (r, θ) := setIntegral_prod g hgi
    _ = ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ))) = _
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Volume
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set

noncomputable def cylinderShell (t₀ t₁ a b : ℝ) : Set CylinderSpace :=
  cylinderComplexEquiv ⁻¹' (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})

theorem cylinderPoint_mem_shell {t₀ t₁ a b t r θ : ℝ}
    (ht : t ∈ Icc t₀ t₁) (hr : r ∈ Icc a b) (hr0 : 0 ≤ r) :
    cylinderPoint t r θ ∈ cylinderShell t₀ t₁ a b := by
  change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
  rw [cylinderComplexEquiv_point]
  exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_nonneg hr0] using hr⟩

theorem isCompact_complexAnnulus (a b : ℝ) : IsCompact {z : ℂ | ‖z‖ ∈ Icc a b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

theorem isCompact_cylinderShell (t₀ t₁ a b : ℝ) : IsCompact (cylinderShell t₀ t₁ a b) := by
  have he : cylinderShell t₀ t₁ a b = cylinderComplexEquiv.symm ''
      (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) := by
    exact (cylinderComplexEquiv.toEquiv.image_symm_eq_preimage _).symm
  rw [he]
  exact (isCompact_Icc.prod (isCompact_complexAnnulus a b)).image continuous_cylinderComplexEquiv_symm

theorem cylinderShell_integral {f : CylinderSpace → ℝ} (hf : Continuous f)
    {t₀ t₁ a b : ℝ} (ht : t₀ ≤ t₁) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ t in t₀..t₁, ∫ r in a..b, r * cylinderAngularAverage f t r := by
  let F : ℝ × ℂ → ℝ := fun p => f (cylinderComplexEquiv.symm p)
  have hF : Continuous F := hf.comp continuous_cylinderComplexEquiv_symm
  have hi : IntegrableOn F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_complexAnnulus a b))
  have he := cylinderComplexEquiv_measurePreserving.setIntegral_preimage_emb
    cylinderComplexEquiv.measurableEmbedding F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
  have he' : (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p := by
    simpa only [F, cylinderShell, MeasurableEquiv.symm_apply_apply] using he
  have hp : (∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p) =
      ∫ t in Icc t₀ t₁, ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, F (t, z) := setIntegral_prod F hi
  rw [he', hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hFt : Continuous (fun z : ℂ => F (t, z)) := hF.comp (continuous_const.prodMk continuous_id)
  rw [complex_annulus_integral hFt ha hab]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  congr 1
  rw [cylinderAngularAverage_eq_centered]
  apply intervalIntegral.integral_congr
  intro θ _
  exact congrArg f (cylinderComplexEquiv_symm_polar t r θ)

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.BallMean
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem halfBall_integral_le_weighted {f : E → ℝ} (hf : Continuous f)
    (x : E) {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ y ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight y)
    (hn : ∀ y ∈ closedBall x r, 0 ≤ f y) :
    c * (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      weightedBallAverage f x r := by
  have hcont : Continuous (fun y : E => f (x + r • y)) :=
    hf.comp (continuous_const.add (continuous_id.const_smul r))
  have hi := hcont.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) (1 / 2))
  have hwi : Integrable (fun y : E => meanWeight y * f (x + r • y)) :=
    (contDiff_meanWeight.continuous.mul hcont).integrable_of_hasCompactSupport
      hasCompactSupport_meanWeight.mul_right
  have hnonneg {y : E} (hy : ‖y‖ ≤ 1) : 0 ≤ f (x + r • y) := by
    apply hn
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (hi.const_mul c)) hwi
  intro y
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
  · rw [indicator_of_mem hy]
    apply mul_le_mul_of_nonneg_right (hc y hy)
    apply hnonneg
    have h : ‖y‖ ≤ 1 / 2 := by simpa using hy
    linarith
  · rw [indicator_of_notMem hy]
    by_cases hy1 : ‖y‖ ≤ 1
    · exact mul_nonneg (meanWeight_nonneg y) (hnonneg hy1)
    · rw [meanWeight_zero (lt_of_not_ge hy1), zero_mul]

theorem exists_uniform_halfBall_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤ C * f x := by
  obtain ⟨c, hc, hminor⟩ := meanWeight_lower_on_half_ball (E := E)
  let C : ℝ := (∫ y : E, meanWeight y) / c + 1
  have hm : 0 ≤ ∫ y : E, meanWeight y := integral_nonneg meanWeight_nonneg
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf x r hr hn hΔ
  have h1 := halfBall_integral_le_weighted hf.continuous x hr hminor hn
  have h2 := weightedBallAverage_le hf x hr hΔ
  have hfx := hn x (mem_closedBall_self hr)
  have h3 : (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      ((∫ y : E, meanWeight y) / c) * f x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith [h1.trans h2]
  dsimp [C]
  nlinarith

theorem halfBall_affine_integral (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x (r / 2), f y := by
  classical
  let g : E → ℝ := (closedBall x (r / 2)).indicator f
  have he (y : E) : (closedBall (0 : E) (1 / 2)).indicator
      (fun y => f (x + r • y)) y = g (x + r • y) := by
    have hm : x + r • y ∈ closedBall x (r / 2) ↔ y ∈ closedBall (0 : E) (1 / 2) := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      rw [div_eq_mul_inv r 2]
      simpa using (mul_le_mul_iff_right₀ hr : r * ‖y‖ ≤ r * (1 / 2) ↔ ‖y‖ ≤ 1 / 2)
    by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
    · simp only [indicator_of_mem hy, g, indicator_of_mem (hm.mpr hy)]
    · simp only [indicator_of_notMem hy, g, indicator_of_notMem (mt hm.mp hy)]
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => g (x + z)) r (hR := hr.le),
    integral_add_left_eq_self g x]
  rw [integral_indicator measurableSet_closedBall]
  rfl

theorem exists_uniform_ball_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 < r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall x (r / 2), f y) ≤ C * r ^ Module.finrank ℝ E * f x := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_halfBall_mean_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro f hf x r hr hn hΔ
  have h := hmean f hf x r hr.le hn hΔ
  rw [halfBall_affine_integral f x hr] at h
  have hp : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have h' := (mul_le_mul_iff_right₀ hp).mpr h
  simpa only [mul_inv_cancel_left₀ hp.ne', mul_left_comm, mul_assoc] using h'

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.SmoothExtension
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local smooth function can be used in global calculus identities without
assuming a smooth extension: a cutoff constructs an extension agreeing on a
whole neighborhood of the chosen closed subset. -/
theorem exists_global_smooth_eq_near_closed {f : E → ℝ} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[nhds x] f := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset hK hW hKW
  obtain ⟨β, hβ, _, hβsupp, hβone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ E) (n := ⊤) hW isClosed_closure hVW
  have hβts : tsupport β ⊆ U := by simpa [tsupport, hβsupp] using hWU
  refine ⟨fun x => β x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport β
    · exact (contMDiff_iff_contDiff.mp hβ).contDiffAt.mul ((hf x (hβts hx)).contDiffAt (hU.mem_nhds (hβts hx)))
    · have he : (fun y => β y * f y) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    rw [(hβone y).mp (subset_closure hy), one_mul]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.CompactChain
section

namespace OAI.Analysis.PDE.Concentration

open Set Metric

/-- The continuous image of a compact convex parameter set has uniformly
bounded finite chains at every fixed spatial resolution. -/
theorem compact_convex_image_uniform_chain
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Type*} [PseudoMetricSpace F] {K : Set P} (hK : IsCompact K)
    (hc : Convex ℝ K) {φ : P → F} (hφ : ContinuousOn φ K)
    {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, 0 < N ∧
      ∀ p ∈ K, ∀ q ∈ K, ∃ γ : ℕ → F,
        γ 0 = φ p ∧ γ N = φ q ∧ (∀ k ≤ N, γ k ∈ φ '' K) ∧
        (∀ k < N, dist (γ (k + 1)) (γ k) ≤ s) := by
  obtain ⟨δ, hδ, hδmap⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) s hs
  obtain ⟨M, hM, hMb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hNr : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 * M / δ).trans hN
  have hNn : 0 < N := by exact_mod_cast hNr
  refine ⟨N, hNn, ?_⟩
  intro p hp q hq
  let v : ℕ → P := fun k => AffineMap.lineMap p q ((k : ℝ) / N)
  refine ⟨fun k => φ (v k), ?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v, hNn.ne']
  · intro k hk
    refine ⟨v k, ?_, rfl⟩
    apply hc.lineMap_mem hp hq
    constructor
    · positivity
    · exact (div_le_one hNr).mpr (by exact_mod_cast hk)
  · intro k hk
    have hv (j : ℕ) (hj : j ≤ N) : v j ∈ K := by
      apply hc.lineMap_mem hp hq
      exact ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hj)⟩
    apply le_of_lt (hδmap _ (hv _ (Nat.succ_le_of_lt hk)) _ (hv _ hk.le) ?_)
    have hpq : dist p q ≤ 2 * M := by
      have hd := norm_sub_le p q
      rw [dist_eq_norm]
      linarith [hMb p hp, hMb q hq]
    have he : dist (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N) = 1 / N := by
      rw [Real.dist_eq]
      have ha : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = 1 / N := by
        push_cast
        ring
      rw [ha, abs_of_pos (by positivity)]
    change dist (AffineMap.lineMap p q _) (AffineMap.lineMap p q _) < δ
    rw [dist_lineMap_lineMap, he]
    calc
      1 / (N : ℝ) * dist p q ≤ 1 / (N : ℝ) * (2 * M) :=
        mul_le_mul_of_nonneg_left hpq (by positivity)
      _ < δ := by
        have h := (div_lt_iff₀ hδ).mp hN
        rw [div_mul_eq_mul_div, one_mul]
        apply (div_lt_iff₀ hNr).mpr
        nlinarith

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.BallChain
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Neighboring ball averages of a nonnegative superharmonic function are
comparable, with a constant independent of the function and the centers. -/
theorem exists_ball_overlap_constant {s : ℝ} (hs : 0 < s) : ∃ D : ℝ, 0 < D ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x x' : E), dist x' x ≤ s →
      (∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      (∫ y in closedBall x' s, f y) ≤ D * ∫ y in closedBall x s, f y := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  let V : ℝ := volume.real (closedBall (0 : E) s)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 hs).ne'
    measure_closedBall_lt_top.ne
  let D : ℝ := C * (6 * s) ^ Module.finrank ℝ E / V
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro f hf x x' hdist hn hΔ
  have hsub {y : E} (hy : y ∈ closedBall x s) : closedBall y (6 * s) ⊆ closedBall x (7 * s) := by
    intro z hz
    have hzy : dist z y ≤ 6 * s := hz
    have hyx : dist y x ≤ s := hy
    change dist z x ≤ 7 * s
    linarith [dist_triangle z y x]
  have hpoint (y : E) (hy : y ∈ closedBall x s) :
      (∫ z in closedBall x' s, f z) ≤ C * (6 * s) ^ Module.finrank ℝ E * f y := by
    have ht : closedBall x' s ⊆ closedBall y (3 * s) := by
      intro z hz
      have hzx : dist z x' ≤ s := hz
      have hxy : dist x y ≤ s := by simpa only [mem_closedBall, dist_comm] using hy
      change dist z y ≤ 3 * s
      linarith [dist_triangle z x' y, dist_triangle x' x y]
    have hnb : ∀ z ∈ closedBall y (3 * s), 0 ≤ f z := by
      intro z hz
      apply hn z (hsub hy ?_)
      exact closedBall_subset_closedBall (by linarith) hz
    have hle : (∫ z in closedBall x' s, f z) ≤ ∫ z in closedBall y (3 * s), f z := by
      apply setIntegral_mono_set
        (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall y (3 * s)))
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        exact hnb z hz
      · exact Eventually.of_forall ht
    have hb := hmean f hf y (6 * s) (by positivity)
      (fun z hz => hn z (hsub hy hz)) (fun z hz => hΔ z (hsub hy hz))
    have hhalf : 6 * s / 2 = 3 * s := by ring
    rw [hhalf] at hb
    exact hle.trans hb
  have hi : IntegrableOn f (closedBall x s) :=
    hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x s)
  have : IsFiniteMeasure (volume.restrict (closedBall x s)) :=
    ⟨by simpa using (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := x) (r := s))⟩
  have hmain := integral_mono_ae (μ := volume.restrict (closedBall x s))
    (integrable_const (∫ z in closedBall x' s, f z))
    (hi.const_mul (C * (6 * s) ^ Module.finrank ℝ E))
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy; exact hpoint y hy)
  rw [integral_const, integral_const_mul, smul_eq_mul] at hmain
  simp only [measureReal_def, Measure.restrict_apply_univ] at hmain
  rw [← measureReal_def, Measure.addHaar_real_closedBall_center] at hmain
  change V * (∫ z in closedBall x' s, f z) ≤
    C * (6 * s) ^ Module.finrank ℝ E * ∫ y in closedBall x s, f y at hmain
  dsimp [D]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hV).mpr
  nlinarith [hmain]

theorem exists_uniform_compact_ball_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, ∀ z ∈ φ '' K, (∫ y in closedBall z s, f y) ≤ M * f x := by
  obtain ⟨N, _, hchains⟩ := compact_convex_image_uniform_chain hK hc hφ hs
  obtain ⟨D, hD, hover⟩ := exists_ball_overlap_constant (E := E) hs
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  refine ⟨D ^ N * (C * (2 * s) ^ Module.finrank ℝ E), by positivity, ?_⟩
  intro f hf hn hΔ x hx z hz
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨γ, hγ0, hγN, hγK, hγdist⟩ := hchains p hp q hq
  have hiter : ∀ j ≤ N, (∫ y in closedBall (γ j) s, f y) ≤
      D ^ j * ∫ y in closedBall (γ 0) s, f y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.lt_of_succ_le hj
      have hstep := hover f hf (γ j) (γ (j + 1)) (hγdist j hjN)
        (hn _ (hγK j hjN.le)) (hΔ _ (hγK j hjN.le))
      calc
        _ ≤ D * ∫ y in closedBall (γ j) s, f y := hstep
        _ ≤ D * (D ^ j * ∫ y in closedBall (γ 0) s, f y) :=
          mul_le_mul_of_nonneg_left (ih hjN.le) hD.le
        _ = _ := by rw [pow_succ]; ring
  have hstart := hmean f hf (φ p) (2 * s) (by positivity)
    (fun y hy => hn _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
    (fun y hy => hΔ _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
  have htwo : 2 * s / 2 = s := by ring
  rw [htwo] at hstart
  have hend := hiter N le_rfl
  rw [hγ0, hγN] at hend
  exact hend.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstart (pow_nonneg hD.le N))

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.CompactMixing
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem compact_integral_le_ball_sum {A : Set E} (hA : IsCompact A)
    {f : E → ℝ} (hf : Continuous f) {s : ℝ} (S : Finset E)
    (hcover : A ⊆ ⋃ z ∈ S, closedBall z s)
    (hn : ∀ z ∈ S, ∀ y ∈ closedBall z s, 0 ≤ f y) :
    (∫ y in A, f y) ≤ ∑ z ∈ S, ∫ y in closedBall z s, f y := by
  classical
  have hi (z : E) : Integrable ((closedBall z s).indicator f) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall z s))
  have hnonneg (z : E) (hz : z ∈ S) (y : E) : 0 ≤ (closedBall z s).indicator f y := by
    by_cases hy : y ∈ closedBall z s
    · simpa only [indicator_of_mem hy] using hn z hz y hy
    · simp only [indicator_of_notMem hy, le_refl]
  have hpoint (y : E) : A.indicator f y ≤ ∑ z ∈ S, (closedBall z s).indicator f y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      calc
        f y = (closedBall z s).indicator f y := (indicator_of_mem hyz f).symm
        _ ≤ ∑ w ∈ S, (closedBall w s).indicator f y :=
          Finset.single_le_sum (fun w hw => hnonneg w hw y) hz
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg (fun z hz => hnonneg z hz y)
  have hh := integral_mono
    ((integrable_indicator_iff hA.measurableSet).mpr (hf.continuousOn.integrableOn_compact hA))
    (MeasureTheory.integrable_finsetSum S (fun z _ => hi z)) hpoint
  rw [integral_indicator hA.measurableSet, MeasureTheory.integral_finsetSum S (fun z _ => hi z)] at hh
  simpa only [integral_indicator measurableSet_closedBall] using hh

/-- A nonnegative superharmonic function controls its whole compact connected
region in L¹ from any point of that region. The constant is constructed from
positive local means, finite chains, and a finite ball cover. -/
theorem exists_uniform_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  classical
  have hA : IsCompact (φ '' K) := hK.image_of_continuousOn hφ
  obtain ⟨S, hSA, hS, hcover⟩ := hA.elim_finite_subcover_image
    (b := φ '' K) (c := fun z => ball z s) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hs⟩)
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_ball_mixing hK hc hφ hs
  refine ⟨(hS.toFinset.card : ℝ) * M + 1, by positivity, ?_⟩
  intro f hf hn hΔ x hx
  have hfx : 0 ≤ f x := hn x hx x (mem_closedBall_self (by positivity))
  have hh := compact_integral_le_ball_sum hA hf.continuous hS.toFinset
    (fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨z, hS.mem_toFinset.mpr hz, ball_subset_closedBall hyz⟩)
    (fun z hz y hy => hn z (hSA (hS.mem_toFinset.mp hz)) y
      (closedBall_subset_closedBall (by linarith) hy))
  have hb : (∑ z ∈ hS.toFinset, ∫ y in closedBall z s, f y) ≤
      (hS.toFinset.card : ℝ) * (M * f x) := by
    calc
      _ ≤ ∑ _z ∈ hS.toFinset, M * f x := Finset.sum_le_sum (fun z hz =>
        hmix f hf hn hΔ x hx z (hSA (hS.mem_toFinset.mp hz)))
      _ = _ := by simp
  nlinarith [hh.trans hb]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.LocalMixing
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Local version of compact-region mixing. The extension away from the
region is constructed and plays no role in the superharmonic assumptions. -/
theorem exists_uniform_local_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ x ∈ φ '' K, closedBall x (7 * s) ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, 0 ≤ f y) → (∀ y ∈ U, Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_volume_mixing hK hc hφ hs
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ
  let A := φ '' K
  let B := (fun p : E × E => p.1 + p.2) '' (A ×ˢ closedBall (0 : E) (7 * s))
  have hA : IsCompact A := hK.image_of_continuousOn hφ
  have hB : IsCompact B := (hA.prod (isCompact_closedBall 0 (7 * s))).image
    (continuous_fst.add continuous_snd)
  have hBU : B ⊆ U := by
    rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    apply hdom x hx
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hB.isClosed hU hBU hf
  have hball {x y : E} (hx : x ∈ A) (hy : y ∈ closedBall x (7 * s)) : y ∈ B := by
    refine ⟨(x, y - x), ⟨hx, ?_⟩, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
    · simp
  have hAB : A ⊆ B := fun x hx => hball hx (mem_closedBall_self (by positivity))
  have hbound := hmix F (hF.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top))
    (fun x hx y hy => by rw [(he y (hball hx hy)).self_of_nhds]; exact hn y (hdom x hx hy))
    (fun x hx y hy => by
      rw [(laplacian_congr_nhds (he y (hball hx hy))).self_of_nhds]
      exact hΔ y (hdom x hx hy))
  have hint : (∫ y in A, F y) = ∫ y in A, f y :=
    setIntegral_congr_fun hA.measurableSet (fun y hy => (he y (hAB hy)).self_of_nhds)
  intro x hx
  have hh := hbound x hx
  change (∫ y in A, F y) ≤ M * F x at hh
  rw [hint, (he x (hAB hx)).self_of_nhds] at hh
  exact hh

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.OuterRegion
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

theorem cylinderShell_eq_image {t₀ t₁ a b : ℝ} (ha : 0 ≤ a) :
    cylinderShell t₀ t₁ a b =
      (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) ''
        (Icc t₀ t₁ ×ˢ (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) := by
  ext x
  constructor
  · intro hx
    let z := (cylinderComplexEquiv x).2
    refine ⟨((cylinderComplexEquiv x).1, ‖z‖, Complex.arg z), ?_, ?_⟩
    · exact ⟨hx.1, hx.2, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · apply cylinderComplexEquiv.injective
      rw [cylinderComplexEquiv_point]
      apply Prod.ext
      · rfl
      · change Complex.polarCoord.symm (‖z‖, Complex.arg z) = z
        simpa only [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
          using Complex.norm_mul_cos_add_sin_mul_I z
  · rintro ⟨⟨t, r, θ⟩, ⟨ht, hr, hθ⟩, rfl⟩
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈
      Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (ha.trans hr.1)] using hr⟩

noncomputable def outerAnnulus : Set CylinderSpace :=
  {x | 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

theorem continuous_cylinderComplexCoordinate : Continuous (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  fun_prop

theorem isOpen_outerAnnulus : IsOpen outerAnnulus :=
  isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm

theorem outerShell_ball_subset {t₀ t₁ : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ 1 2) : closedBall x (7 * (1 / 64)) ⊆ outerAnnulus := by
  intro y hy
  have hxy := cylinderComplexCoordinate_dist_le y x
  have hnorm := abs_norm_sub_norm_le ((cylinderComplexEquiv y).2) ((cylinderComplexEquiv x).2)
  have hd : dist y x ≤ 7 * (1 / 64) := hy
  rw [← dist_eq_norm] at hnorm
  have hlo : (1 : ℝ) ≤ ‖(cylinderComplexEquiv x).2‖ := hx.2.1
  have hhi : ‖(cylinderComplexEquiv x).2‖ ≤ (2 : ℝ) := hx.2.2
  change 1 / 2 < ‖(cylinderComplexEquiv y).2‖ ∧ ‖(cylinderComplexEquiv y).2‖ < 4
  constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2]

/-- Uniform outer-annulus mixing, with no probabilistic or Harnack premise.
The constant depends only on the fixed time interval. -/
theorem exists_outerShell_mixing_constant (t₀ t₁ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ y ∈ outerAnnulus, 0 ≤ f y) → (∀ y ∈ outerAnnulus, Δ f y ≤ 0) →
      ∀ x ∈ cylinderShell t₀ t₁ 1 2,
        (∫ y in cylinderShell t₀ t₁ 1 2, f y) ≤ M * f x := by
  let K : Set (ℝ × ℝ × ℝ) := Icc t₀ t₁ ×ˢ (Icc 1 2 ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have he := cylinderShell_eq_image (t₀ := t₀) (t₁ := t₁) (a := 1) (b := 2) (by norm_num)
  obtain ⟨M, hM, hm⟩ := exists_uniform_local_compact_volume_mixing hK hconv
    contDiff_cylinderPoint.continuous.continuousOn (show (0 : ℝ) < 1 / 64 by norm_num)
    isOpen_outerAnnulus (fun x hx => outerShell_ball_subset (by rw [he]; exact hx))
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ x hx
  rw [he] at hx ⊢
  exact hm f hf hn hΔ x hx

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Boundary
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology

theorem cylinderShell_mem_interior {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (ht : (cylinderComplexEquiv x).1 ∈ Ioo t₀ t₁)
    (hr : ‖(cylinderComplexEquiv x).2‖ ∈ Ioo a b) :
    x ∈ interior (cylinderShell t₀ t₁ a b) := by
  let S : Set CylinderSpace := {y | (cylinderComplexEquiv y).1 ∈ Ioo t₀ t₁ ∧
    ‖(cylinderComplexEquiv y).2‖ ∈ Ioo a b}
  have htime : Continuous (fun y : CylinderSpace => (cylinderComplexEquiv y).1) := by
    simp only [cylinderComplexEquiv_apply]
    fun_prop
  have hS : IsOpen S := (isOpen_Ioo.preimage htime).inter
    (isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm)
  have hsub : S ⊆ cylinderShell t₀ t₁ a b := fun y hy =>
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hS.mem_nhds ⟨ht, hr⟩) hsub)

theorem cylinderShell_boundary {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ a b) (hi : x ∉ interior (cylinderShell t₀ t₁ a b)) :
    (cylinderComplexEquiv x).1 = t₀ ∨ (cylinderComplexEquiv x).1 = t₁ ∨
      ‖(cylinderComplexEquiv x).2‖ = a ∨ ‖(cylinderComplexEquiv x).2‖ = b := by
  by_cases h0 : (cylinderComplexEquiv x).1 = t₀
  · exact Or.inl h0
  by_cases h1 : (cylinderComplexEquiv x).1 = t₁
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ‖(cylinderComplexEquiv x).2‖ = a
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ‖(cylinderComplexEquiv x).2‖ = b
  · exact Or.inr (Or.inr (Or.inr h3))
  exact False.elim (hi (cylinderShell_mem_interior
    ⟨lt_of_le_of_ne hx.1.1 (fun h => h0 h.symm), lt_of_le_of_ne hx.1.2 h1⟩
    ⟨lt_of_le_of_ne hx.2.1 (fun h => h2 h.symm), lt_of_le_of_ne hx.2.2 h3⟩))

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Maximum
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem laplacian_maximum {f : CylinderSpace → ℝ} {K : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (a := fun _ (_ : Fin 3) => (1 : ℝ))
    (v := fun _ => EuclideanSpace.basisFun (Fin 3) ℝ) hK hf
  · intro x hx i
    norm_num
  · intro x hx
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · intro x hx
    have h := hΔ x hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)] at h
    simpa only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · exact hbd

theorem laplacian_maximum_on {f : CylinderSpace → ℝ} {K U : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hbound := laplacian_maximum hK (hF.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)) (fun x hx => by
    rw [(laplacian_congr_nhds (he x (interior_subset hx))).self_of_nhds]
    exact hΔ x hx) (fun x hx hxi => by rw [(he x hx).self_of_nhds]; exact hbd x hx hxi)
  intro x hx
  have h := hbound x hx
  rwa [(he x hx).self_of_nhds] at h

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.EscapeFunction
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

theorem cylinderTimeWeight_second_deriv (t : ℝ) :
    deriv (deriv cylinderTimeWeight) t = -cylinderTimeWeight t / 100 := by
  have he : deriv cylinderTimeWeight = cylinderTimeWeightDeriv :=
    funext (fun s => (hasDerivAt_cylinderTimeWeight s).deriv)
  rw [he, (hasDerivAt_cylinderTimeWeightDeriv t).deriv]

noncomputable def cylinderEscapeFunction (ρ : ℝ) : CylinderSpace → ℝ :=
  cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)

theorem contDiffOn_cylinderEscapeFunction (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeFunction ρ) cylinderAxisComplement :=
  contDiffOn_cylinderSeparable contDiff_cylinderTimeWeight (contDiffOn_cylinderEscapeBarrier ρ)

theorem laplacian_cylinderEscapeFunction_nonneg {ρ : ℝ} (hρ : 0 < ρ)
    {x : CylinderSpace} (hx : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1) :
    0 ≤ Δ (cylinderEscapeFunction ρ) x := by
  rw [cylinderShell_eq_image hρ.le] at hx
  obtain ⟨⟨t, r, θ⟩, hp, rfl⟩ := hx
  have ht := hp.1
  have hr := hp.2.1
  change 0 ≤ Δ (cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ))
    (cylinderPoint t r θ)
  rw [laplacian_cylinderSeparable contDiff_cylinderTimeWeight
    (contDiffOn_cylinderEscapeBarrier ρ) t r θ (hρ.trans_le hr.1),
    cylinderTimeWeight_second_deriv]
  have h := mul_nonneg (cylinderTimeWeight_nonneg ht)
    (sub_nonneg.mpr (cylinderEscapeBarrier_subsolution hρ hr.1 hr.2))
  nlinarith

/-- The genuine finite-cylinder escape estimate. Its outer-boundary input is
pointwise data, and its conclusion is obtained by the Laplacian maximum principle. -/
theorem cylinder_escape_lower {ρ m : ℝ} {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hρ : 0 < ρ) (hρ2 : 2 * ρ ≤ 1) (hm : 0 ≤ m)
    (hU : IsOpen U)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, 0 ≤ f x)
    (hΔ : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, Δ f x ≤ 0)
    (houter : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1,
      ‖(cylinderComplexEquiv x).2‖ = 1 → m ≤ f x) (θ : ℝ) :
    m * (Real.log 2 / (2 * (-Real.log ρ))) ≤ f (cylinderPoint 0 (2 * ρ) θ) := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1
  let b := cylinderEscapeFunction ρ
  let c := m / cylinderEscapeBarrier ρ 1
  let v : CylinderSpace → ℝ := c • b - f
  have hρ1 : ρ < 1 := by linarith
  have hS := cylinderEscapeBarrier_outer_pos hρ hρ1
  have hc : 0 ≤ c := div_nonneg hm hS.le
  have hKA : K ⊆ cylinderAxisComplement := by
    intro x hx
    apply norm_pos_iff.mp
    exact hρ.trans_le hx.2.1
  have hKV : K ⊆ U ∩ cylinderAxisComplement := fun x hx => ⟨hKU hx, hKA hx⟩
  have hb : ContDiffOn ℝ ∞ b cylinderAxisComplement := contDiffOn_cylinderEscapeFunction ρ
  have hv : ContDiffOn ℝ ∞ v (U ∩ cylinderAxisComplement) :=
    ((contDiffOn_const.smul (hb.mono inter_subset_right)).sub (hf.mono inter_subset_left))
  have hbound : ∀ x ∈ K, v x ≤ 0 := by
    apply laplacian_maximum_on (isCompact_cylinderShell _ _ _ _)
      (hU.inter isOpen_cylinderAxisComplement) hKV hv
    · intro x hx
      have hxK : x ∈ K := interior_subset hx
      have hbx : ContDiffAt ℝ 2 b x :=
        ((hb x (hKA hxK)).contDiffAt
          (isOpen_cylinderAxisComplement.mem_nhds (hKA hxK))).of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)
      have hfx : ContDiffAt ℝ 2 f x :=
        ((hf x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)
      have hcb : ContDiffAt ℝ 2 (c • b) x := contDiffAt_const.smul hbx
      change 0 ≤ Δ (c • b - f) x
      rw [hcb.laplacian_sub hfx, laplacian_smul c hbx]
      exact sub_nonneg.mpr (le_trans (hΔ x hxK)
        (mul_nonneg hc (laplacian_cylinderEscapeFunction_nonneg hρ hxK)))
    · intro x hx hi
      have hnonneg := hn x hx
      have hxTime : (cylinderComplexEquiv x).1 = x 0 := by
        simp only [cylinderComplexEquiv_apply]
      change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ) x - f x ≤ 0
      rcases cylinderShell_boundary hx hi with ht | ht | hr | hr
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.2, zero_mul, mul_zero]
        linarith
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.1, zero_mul, mul_zero]
        linarith
      · simp only [cylinderSeparable, hr, cylinderEscapeBarrier_inner, mul_zero]
        linarith
      · have hmf := houter x hx hr
        have hw : cylinderTimeWeight (x 0) ≤ 1 := Real.cos_le_one _
        have he : c * (cylinderTimeWeight (x 0) * cylinderEscapeBarrier ρ 1) =
            m * cylinderTimeWeight (x 0) := by
          dsimp [c]
          field_simp
        simp only [cylinderSeparable, hr, he]
        nlinarith [mul_le_mul_of_nonneg_left hw hm]
  have ht : (0 : ℝ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]
    constructor <;> nlinarith [Real.pi_pos]
  have hp : cylinderPoint 0 (2 * ρ) θ ∈ K :=
    cylinderPoint_mem_shell ht ⟨by linarith, hρ2⟩ (by positivity)
  have hpoint := hbound _ hp
  change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
    (cylinderPoint 0 (2 * ρ) θ) - f (cylinderPoint 0 (2 * ρ) θ) ≤ 0 at hpoint
  rw [cylinderSeparable_apply _ _ _ _ _ (by positivity)] at hpoint
  have hw0 : cylinderTimeWeight 0 = 1 := by simp [cylinderTimeWeight]
  rw [hw0, one_mul] at hpoint
  have hlo := mul_le_mul_of_nonneg_left (cylinderEscapeBarrier_ratio_lower hρ hρ1) hm
  dsimp [c] at hpoint
  nlinarith [show m * (cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1) =
    (m / cylinderEscapeBarrier ρ 1) * cylinderEscapeBarrier ρ (2 * ρ) by ring]

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Average
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

noncomputable def cylinderAverage (f : CylinderSpace → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
    cylinderTimeWeight t * cylinderAngularAverage f t r

theorem cylinderTimeEnd_pos : 0 < cylinderTimeEnd := by
  dsimp [cylinderTimeEnd]
  positivity

theorem contDiff_cylinderAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cylinderAverage f) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      cylinderTimeWeight p.2 * cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderTimeWeight.comp contDiff_snd).mul
      ((contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst))
  exact contDiff_intervalAverage hA (by linarith [cylinderTimeEnd_pos])

theorem cylinderAngularAverage_nonneg {f : CylinderSpace → ℝ} {t r : ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAngularAverage f t r :=
  intervalIntegral.integral_nonneg (by positivity) hf

theorem cylinderAverage_nonneg {f : CylinderSpace → ℝ} {r : ℝ}
    (hf : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAverage f r := by
  apply intervalIntegral.integral_nonneg (by linarith [cylinderTimeEnd_pos])
  intro t ht
  exact mul_nonneg (cylinderTimeWeight_nonneg ht) (cylinderAngularAverage_nonneg (hf t ht))

theorem cylinderAverage_first_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (cylinderAverage f) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

theorem cylinderAverage_second_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (deriv (cylinderAverage f)) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact second_deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r

/-- The radial inequality is derived from the genuine three-dimensional
Laplacian and from nonnegative values on the two time faces. -/
theorem cylinderAverage_radialHelmholtz_nonpos {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : r ≠ 0)
    (hΔ : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0)
    (hleft : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint (-cylinderTimeEnd) r θ))
    (hright : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint cylinderTimeEnd r θ)) :
    radialHelmholtz (cylinderAverage f) r ≤ 0 := by
  have hA := contDiff_cylinderAngularAverage hf
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  have hA1 : Continuous (fun t => deriv (fun s => cylinderAngularAverage f t s) r) :=
    continuous_firstPartial_slice hswap r
  have hA2 : Continuous (fun t => deriv (deriv (fun s => cylinderAngularAverage f t s)) r) :=
    continuous_secondPartial_slice hswap r
  have hAt : ContDiff ℝ ∞ (fun t => cylinderAngularAverage f t r) :=
    hA.comp (contDiff_id.prodMk contDiff_const)
  have hAt2 : Continuous (deriv (deriv (fun t => cylinderAngularAverage f t r))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hAt).2).2.continuous
  have hpoint : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r ≤
          -deriv (deriv (fun s => cylinderAngularAverage f s r)) t := by
    intro t ht
    have hn := intervalIntegral.integral_nonneg (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ hθ => neg_nonneg.mpr (hΔ t ht θ hθ))
    rw [intervalIntegral.integral_neg] at hn
    have he := cylinderAngularAverage_laplacian hf t r hr
    linarith
  have hweight := contDiff_cylinderTimeWeight.continuous
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)
    ((hweight.mul (hA2.add (hA1.div_const r))).intervalIntegrable _ _)
    ((hweight.mul hAt2.neg).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (cylinderTimeWeight_nonneg ht))
  have heleft : (fun t => cylinderTimeWeight t *
      (deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r)) =
      (fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r) := by
    funext t; ring
  have heright : (fun t => cylinderTimeWeight t *
      -deriv (deriv (fun s => cylinderAngularAverage f s r)) t) =
      (fun t => -(cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f s r)) t)) := by
    funext t; ring
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at hmono
  rw [heleft, heright, intervalIntegral.integral_add
    (f := fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r)
    (g := fun t => (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r)
    ((hweight.mul hA2).intervalIntegrable _ _)
    (((hweight.mul hA1).div_const r).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    ← cylinderAverage_second_deriv hf, ← cylinderAverage_first_deriv hf] at hmono
  have htime := cylinderTimeWeight_second_deriv_lower (hAt.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top))
    (cylinderAngularAverage_nonneg hleft) (cylinderAngularAverage_nonneg hright)
  change -(cylinderAverage f r) / 100 ≤ _ at htime
  dsimp [radialHelmholtz]
  linarith

theorem cylinderAverage_logarithmic_lower {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  have ha3 : a ≤ 3 := by linarith
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  apply radialHelmholtz_unit_lower ha ha1 (contDiff_cylinderAverage hf).continuous.continuousOn
    ((contDiff_cylinderAverage hf).of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffOn
  · intro r hr
    exact cylinderAverage_radialHelmholtz_nonpos hf (ha.trans hr.1).ne' (hΔ r hr)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨le_rfl, htime⟩)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨htime, le_rfl⟩)
  · exact cylinderAverage_nonneg (hnonneg a ⟨le_rfl, ha3⟩)
  · exact cylinderAverage_nonneg (hnonneg 3 ⟨ha3, le_rfl⟩)

theorem cylinderAverage_congr {f g : CylinderSpace → ℝ} {r : ℝ}
    (he : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f (cylinderPoint t r θ) = g (cylinderPoint t r θ)) :
    cylinderAverage f r = cylinderAverage g r := by
  unfold cylinderAverage cylinderAngularAverage
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)] at ht
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  exact he t ht θ hθ

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.RadialVolume
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set
open scoped ContDiff

/-- A fixed annular radial integral controls the inner trace of every
nonnegative supersolution. This removes the lower-dimensional trace from
the outer-cylinder mixing problem. -/
theorem exists_radial_trace_integral_constant : ∃ c : ℝ, 0 < c ∧
    ∀ H : ℝ → ℝ, ContinuousOn H (Icc 1 3) → ContDiffOn ℝ 2 H (Ioo 1 3) →
      (∀ r ∈ Ioo 1 3, radialHelmholtz H r ≤ 0) → 0 ≤ H 1 → 0 ≤ H 3 →
      c * H 1 ≤ ∫ r in (1 : ℝ)..2, H r := by
  have hRct : ContinuousOn cylinderRadialBarrier (Icc 1 2) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono (fun r hr => by
      change 0 < r
      linarith [hr.1])
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by constructor <;> norm_num⟩ hRct
  have hRz : 0 < cylinderRadialBarrier z := cylinderRadialBarrier_pos (by linarith [hz.1])
    (by linarith [hz.2])
  have hR1 : 0 < cylinderRadialBarrier 1 := cylinderRadialBarrier_pos (by norm_num) (by norm_num)
  refine ⟨cylinderRadialBarrier z / cylinderRadialBarrier 1, div_pos hRz hR1, ?_⟩
  intro H hct hH hL h1 h3
  have hbound := radialHelmholtz_logarithmic_lower (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3) hct hH hL h1 h3
  have hle (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
      cylinderRadialBarrier z / cylinderRadialBarrier 1 * H 1 ≤ H r := by
    calc
      _ = H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier z := by ring
      _ ≤ H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier r :=
        mul_le_mul_of_nonneg_left (hmin hr) (div_nonneg h1 hR1.le)
      _ ≤ H r := hbound r ⟨hr.1, by linarith [hr.2]⟩
  have hi : IntervalIntegrable H volume 1 2 :=
    (hct.mono (by intro r hr; exact ⟨hr.1, by linarith [hr.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    intervalIntegrable_const hi hle
  simpa only [intervalIntegral.integral_const, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_smul] using hh

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Trace
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

theorem integral_cylinderAverage_le_volume {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, 0 ≤ f x) :
    (∫ r in (1 : ℝ)..2, cylinderAverage f r) ≤
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hA := contDiff_cylinderAngularAverage hf
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderTimeWeight p.1 * cylinderAngularAverage f p.1 p.2) :=
    (contDiff_cylinderTimeWeight.comp contDiff_fst).mul hA
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * cylinderAngularAverage f p.1 p.2) :=
    contDiff_snd.mul hA
  have hWi := (contDiff_intervalAverage hW (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hRi := (contDiff_intervalAverage hR (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hswap : (∫ r in (1 : ℝ)..2, cylinderAverage f r) =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        ∫ r in (1 : ℝ)..2, cylinderTimeWeight t * cylinderAngularAverage f t r := by
    apply intervalIntegral_intervalIntegral_swap
    exact ((hW.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hswap, cylinderShell_integral hf.continuous htime (by norm_num) (by norm_num)]
  apply intervalIntegral.integral_mono_on htime
    (hWi.intervalIntegrable _ _) (hRi.intervalIntegrable _ _)
  intro t ht
  dsimp only
  have hAslice : Continuous (fun r => cylinderAngularAverage f t r) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have hWslice : Continuous (fun r => cylinderTimeWeight t * cylinderAngularAverage f t r) :=
    continuous_const.mul hAslice
  have hRslice : Continuous (fun r => r * cylinderAngularAverage f t r) := continuous_id.mul hAslice
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWslice.intervalIntegrable _ _) (hRslice.intervalIntegrable _ _)
  intro r hr
  have hnonneg : 0 ≤ cylinderAngularAverage f t r := by
    apply cylinderAngularAverage_nonneg
    intro θ _
    apply hn
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
      {z : ℂ | ‖z‖ ∈ Icc 1 2}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] using hr⟩
  apply mul_le_mul_of_nonneg_right _ hnonneg
  exact (Real.cos_le_one (t / 10)).trans hr.1

theorem exists_cylinder_trace_volume_constant : ∃ C : ℝ, 0 < C ∧
    ∀ f : CylinderSpace → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, 0 ≤ f x) →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, Δ f x ≤ 0) →
      cylinderAverage f 1 ≤ C * ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  obtain ⟨c, hc, htrace⟩ := exists_radial_trace_integral_constant
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro f hf hn hΔ
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hH := contDiff_cylinderAverage hf
  have hnonneg (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) : 0 ≤ cylinderAverage f r := by
    apply cylinderAverage_nonneg
    intro t ht θ _
    exact hn _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))
  have hradial (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 3) : radialHelmholtz (cylinderAverage f) r ≤ 0 := by
    apply cylinderAverage_radialHelmholtz_nonpos hf (by linarith [hr.1] : r ≠ 0)
    · intro t ht θ _
      exact hΔ _ (cylinderPoint_mem_shell ht (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨le_rfl, htime⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨htime, le_rfl⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
  have ht := htrace (cylinderAverage f) hH.continuous.continuousOn (hH.of_le (by first | exact le_top | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffOn
    hradial (hnonneg 1 ⟨le_rfl, by norm_num⟩) (hnonneg 3 ⟨by norm_num, le_rfl⟩)
  have hv := integral_cylinderAverage_le_volume hf (fun x hx => hn x
    ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩)
  have hh := mul_le_mul_of_nonneg_left (ht.trans hv) (inv_nonneg.mpr hc.le)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hh

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.OuterTrace
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

/-- Every point of the fixed outer annulus controls the weighted radius-one
cylinder trace of a nonnegative superharmonic function. -/
theorem exists_outer_trace_constant : ∃ D : ℝ, 0 < D ∧
    ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ x ∈ outerAnnulus, 0 ≤ f x) → (∀ x ∈ outerAnnulus, Δ f x ≤ 0) →
      ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2,
        cylinderAverage f 1 ≤ D * f x := by
  obtain ⟨C, hC, htrace⟩ := exists_cylinder_trace_volume_constant
  obtain ⟨M, hM, hmix⟩ := exists_outerShell_mixing_constant (-cylinderTimeEnd) cylinderTimeEnd
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro f hf hn hΔ
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3
  have hK : IsCompact K := isCompact_cylinderShell _ _ _ _
  have hKU : K ⊆ outerAnnulus := by
    intro x hx
    have hlo := hx.2.1
    have hhi := hx.2.2
    change 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4
    constructor <;> linarith
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed isOpen_outerAnnulus hKU hf
  have hpoint {t r θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) (hr : r ∈ Icc (1 : ℝ) 3) :
      F (cylinderPoint t r θ) = f (cylinderPoint t r θ) :=
    (he _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))).self_of_nhds
  have havg : cylinderAverage F 1 = cylinderAverage f 1 :=
    cylinderAverage_congr (fun t ht θ _ => hpoint ht ⟨le_rfl, by norm_num⟩)
  have hsmall : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 ⊆ K := by
    intro x hx
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  have hint : (∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, F x) =
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x :=
    setIntegral_congr_fun (isCompact_cylinderShell _ _ _ _).measurableSet
      (fun x hx => (he x (hsmall hx)).self_of_nhds)
  have hbound := htrace F hF
    (fun x hx => by rw [(he x hx).self_of_nhds]; exact hn x (hKU hx))
    (fun x hx => by
      rw [(laplacian_congr_nhds (he x hx)).self_of_nhds]
      exact hΔ x (hKU hx))
  rw [havg, hint] at hbound
  intro x hx
  exact hbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmix f hf hn hΔ x hx) hC.le)

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.LocalCylinder
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- Logarithmic radial propagation for a genuinely local smooth
superharmonic function. The global smooth extension is constructed internally. -/
theorem cylinderAverage_logarithmic_lower_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hdom : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), cylinderPoint t r θ ∈ U)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  let P : Set (ℝ × ℝ × ℝ) := Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
    (Icc a 3 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  let K : Set CylinderSpace := (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) '' P
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    contDiff_cylinderPoint.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact hdom p.2.1 hp.2.1 p.1 hp.1 p.2.2 hp.2.2
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hpoint {r t θ : ℝ} (hr : r ∈ Icc a 3) (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd)
      (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : F =ᶠ[nhds (cylinderPoint t r θ)] f :=
    he _ ⟨(t, r, θ), ⟨ht, hr, hθ⟩, rfl⟩
  have hresult := cylinderAverage_logarithmic_lower hF ha ha1
    (fun r hr t ht θ hθ => by rw [(hpoint hr ht hθ).self_of_nhds]; exact hnonneg r hr t ht θ hθ)
    (fun r hr t ht θ hθ => by
      rw [(laplacian_congr_nhds (hpoint (Ioo_subset_Icc_self hr) ht hθ)).self_of_nhds]
      exact hΔ r hr t ht θ hθ)
  have heavg (r : ℝ) (hr : r ∈ Icc a 3) : cylinderAverage F r = cylinderAverage f r :=
    cylinderAverage_congr (fun _ ht _ hθ => (hpoint hr ht hθ).self_of_nhds)
  rw [heavg a ⟨le_rfl, by linarith⟩, heavg 1 ⟨ha1.le, by norm_num⟩] at hresult
  exact hresult

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Lower
section

namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

noncomputable def cylinderAnnulus (a : ℝ) : Set CylinderSpace :=
  {x | a < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}

theorem isOpen_cylinderAnnulus (a : ℝ) : IsOpen (cylinderAnnulus a) :=
  (isOpen_Ioi.preimage continuous_cylinderComplexCoordinate.norm).inter
    (isOpen_Iio.preimage continuous_cylinderComplexCoordinate.norm)

theorem cylinderPoint_mem_annulus {a t r θ : ℝ} (hr : 0 ≤ r) (har : a < r) (hr4 : r < 4) :
    cylinderPoint t r θ ∈ cylinderAnnulus a := by
  change a < ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ ∧
    ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ < 4
  simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
    using And.intro har hr4

/-- The two logarithmic propagation factors are derived from the PDE:
radial averaging, outer-annulus mixing, and the inner escape comparison. -/
theorem exists_cylinder_logarithmic_lower_constant : ∃ D : ℝ, 0 < D ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      cylinderAverage f ρ * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
        (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hmix⟩ := exists_outer_trace_constant
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hOU : outerAnnulus ⊆ cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by dsimp [outerAnnulus] at hx; linarith [hx.1], hx.2⟩
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmean : 0 ≤ cylinderAverage f 1 := by
    apply cylinderAverage_nonneg
    intro t ht θ hθ
    exact hn _ (cylinderPoint_mem_annulus (by norm_num) (by linarith) (by norm_num))
  have hescape := cylinder_escape_lower hρ hρ2 (div_nonneg hmean hD.le)
    (isOpen_cylinderAnnulus (ρ / 2)) hKU hf
    (fun x hx => hn x (hKU hx)) (fun x hx => hΔ x (hKU hx))
    (m := cylinderAverage f 1 / D) (fun x hx hr => by
      apply (div_le_iff₀ hD).mpr
      have hx' : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 :=
        ⟨hx.1, by change ‖(cylinderComplexEquiv x).2‖ ∈ Icc (1 : ℝ) 2; rw [hr]; norm_num⟩
      simpa only [mul_comm] using hmix f (hf.mono hOU)
        (fun y hy => hn y (hOU hy)) (fun y hy => hΔ y (hOU hy)) x hx') θ
  have hprop := cylinderAverage_logarithmic_lower_on (isOpen_cylinderAnnulus (ρ / 2))
    hf hρ hρ1
    (fun r hr t ht θ hθ => cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2]))
    (fun r hr t ht θ hθ => hn _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
    (fun r hr t ht θ hθ => hΔ _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
  have hB : 0 ≤ Real.log 2 / (2 * (-Real.log ρ)) := by
    apply div_nonneg (Real.log_nonneg (by norm_num))
    exact mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le))
  have h1 := mul_le_mul_of_nonneg_right hprop hB
  have h2 := mul_le_mul_of_nonneg_left hescape hD.le
  have he : D * (cylinderAverage f 1 / D * (Real.log 2 / (2 * (-Real.log ρ)))) =
      cylinderAverage f 1 * (Real.log 2 / (2 * (-Real.log ρ))) := by
    field_simp
  rw [he] at h2
  exact h1.trans h2

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.LogLoss
section

namespace OAI.Analysis.PDE.Concentration

/-- Clearing the two positive logarithmic propagation factors gives a
quadratic logarithmic loss, uniformly in the inner radius. -/
theorem logarithmic_factors_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2)) * (Real.log 3 - Real.log ρ) ^ 2 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 < Real.log 3 - Real.log ρ := by linarith
  have hden : 0 < 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) := by positivity
  have he : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) =
      (H * (Real.log 3 * Real.log 2)) /
        (8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ)) := by
    field_simp
    ring
  rw [he] at h
  have hh := (div_le_iff₀ hden).mp h
  have hs : 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) ≤
      8 * (Real.log 3 - Real.log ρ) ^ 2 := by nlinarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hD hv))
  have hfinal := (le_div_iff₀ (mul_pos hp hr)).mpr hh'
  convert hfinal using 1 <;> first | rfl | ring

theorem logarithmic_factors_cubic_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2) *
      (1 + |Real.log ρ|) ^ 3 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 ≤ Real.log 3 - Real.log ρ := by linarith
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg (Real.log_neg hρ hρ1)
  have hbase : Real.log 3 - Real.log ρ ≤ (Real.log 3 + 1) * (1 + |Real.log ρ|) := by
    rw [habs]
    nlinarith [mul_nonneg hp.le hq.le]
  have hs := pow_le_pow_left₀ hL hbase 2
  have hcub : (1 + |Real.log ρ|) ^ 2 ≤ (1 + |Real.log ρ|) ^ 3 := by
    nlinarith [sq_nonneg (1 + |Real.log ρ|), abs_nonneg (Real.log ρ),
      mul_nonneg (sq_nonneg (1 + |Real.log ρ|)) (abs_nonneg (Real.log ρ))]
  have hs' : (Real.log 3 - Real.log ρ) ^ 2 ≤
      (Real.log 3 + 1) ^ 2 * (1 + |Real.log ρ|) ^ 3 := by
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcub (sq_nonneg _))
  have hc : 0 ≤ 8 * D / (Real.log 3 * Real.log 2) := by positivity
  exact (logarithmic_factors_upper hρ hρ1 hD hv h).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hc) hv])

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.TimeTrace
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology

theorem cylinderTimeWeight_half_le {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ cylinderTimeWeight t := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t / 10)
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  dsimp [cylinderTimeWeight]
  nlinarith

theorem time_integral_le_weighted_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd, 0 ≤ g t) :
    (∫ t in (1 : ℝ)..2, g t) ≤
      2 * ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
  have hleft : -cylinderTimeEnd ≤ (1 : ℝ) := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_pos]
  have hright : (2 : ℝ) ≤ cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_gt_three]
  have hwg : Continuous (fun t => cylinderTimeWeight t * g t) :=
    contDiff_cylinderTimeWeight.continuous.mul hg
  have hsmall : (∫ t in (1 : ℝ)..2, g t) ≤
      ∫ t in (1 : ℝ)..2, 2 * (cylinderTimeWeight t * g t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
      ((continuous_const.mul hwg).intervalIntegrable _ _)
    intro t ht
    change g t ≤ 2 * (cylinderTimeWeight t * g t)
    have hgt := hn t ⟨hleft.trans ht.1, ht.2.trans hright⟩
    have hw := cylinderTimeWeight_half_le ht
    nlinarith [mul_le_mul_of_nonneg_right hw hgt]
  rw [intervalIntegral.integral_const_mul] at hsmall
  have hlarge : (∫ t in (1 : ℝ)..2, cylinderTimeWeight t * g t) ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
    apply intervalIntegral.integral_mono_interval hleft (by norm_num) hright _
      (hwg.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (cylinderTimeWeight_nonneg ⟨ht.1.le, ht.2⟩) (hn t ⟨ht.1.le, ht.2⟩)
  linarith

theorem cylinderTimeTrace_le_average {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (ρ : ℝ)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  have hg : Continuous (fun t => cylinderAngularAverage f t ρ) :=
    (contDiff_cylinderAngularAverage hf).continuous.comp (continuous_id.prodMk continuous_const)
  exact time_integral_le_weighted_integral hg
    (fun t ht => cylinderAngularAverage_nonneg (hn t ht))

theorem cylinderTimeTrace_le_average_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆ U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ, 0 ≤ f x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ).isClosed hU hKU hf
  have hpoint {t θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) :
      F (cylinderPoint t ρ θ) = f (cylinderPoint t ρ θ) :=
    (he _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).self_of_nhds
  have hbound := cylinderTimeTrace_le_average hF ρ (fun t ht θ hθ => by
    rw [hpoint ht]
    exact hn _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ))
  have hmean : cylinderAverage F ρ = cylinderAverage f ρ :=
    cylinderAverage_congr (fun t ht θ hθ => hpoint ht)
  have htrace : (∫ t in (1 : ℝ)..2, cylinderAngularAverage F t ρ) =
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    have htL : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
      dsimp [cylinderTimeEnd]
      constructor <;> nlinarith [Real.pi_gt_three, ht'.1, ht'.2]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hpoint htL
  rwa [hmean, htrace] at hbound

end OAI.Analysis.PDE.Concentration

end
-- OAI.Analysis.PDE.Concentration.Cylinder.Estimate
section

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- Deterministic cylinder concentration with the cubic logarithmic loss.
Every input is a local smoothness, positivity, or Laplacian condition; the
radial propagation and the angular/time mixing are proved above. -/
theorem exists_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
        C * (1 + |Real.log ρ|) ^ 3 * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hlower⟩ := exists_cylinder_logarithmic_lower_constant
  let C := 2 * (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2)
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hv : 0 ≤ f (cylinderPoint 0 (2 * ρ) θ) := hn _
    (cylinderPoint_mem_annulus (by positivity) (by linarith) (by linarith))
  have hweighted := logarithmic_factors_cubic_upper hρ hρ1 hD.le hv
    (hlower ρ hρ hρ2 f hf hn hΔ θ)
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have htime := cylinderTimeTrace_le_average_on (isOpen_cylinderAnnulus (ρ / 2)) hf hρ.le
    hKU (fun x hx => hn x (hKU hx))
  dsimp [C]
  nlinarith

/-- Source radii: the initial point is at transverse radius `4a`, while
the full later cylinder has radius `2a`. -/
theorem exists_source_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), 0 < a → 4 * a ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus a) →
      (∀ x ∈ cylinderAnnulus a, 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus a, Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (cylinderPoint t (2 * a) φ)) ≤
        C * (1 + |Real.log (2 * a)|) ^ 3 * f (cylinderPoint 0 (4 * a) θ) := by
  obtain ⟨C, hC, hbound⟩ := exists_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 f hf hn hΔ θ
  have hrad : 2 * (2 * a) = 4 * a := by ring
  have hhalf : (2 * a) / 2 = a := by ring
  have hf' : ContDiffOn ℝ ∞ f (cylinderAnnulus ((2 * a) / 2)) := by simpa only [hhalf] using hf
  have hn' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), 0 ≤ f x := by simpa only [hhalf] using hn
  have hΔ' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), Δ f x ≤ 0 := by simpa only [hhalf] using hΔ
  simpa only [hrad, cylinderAngularAverage] using
    hbound (2 * a) (by positivity) (by linarith) f hf' hn' hΔ' θ

end OAI.Analysis.PDE.Concentration

end

open OAI.Analysis.PDE.Concentration OMA.S_wpc_local_smoothing_conjecture
open Real

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  obtain ⟨C,hC,h⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C,hC,?_⟩
  intro a ha ha4
  dsimp only
  intro F hF
  have hr (x : CylinderSpace) : ‖(cylinderComplexEquiv x).2‖ = √((x 1)^2+(x 2)^2) := by
    rw [cylinderComplexEquiv_apply, Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  have hu : cylinderAnnulus a = {x : Space 3 | a < √((x 1)^2+(x 2)^2) ∧ √((x 1)^2+(x 2)^2) < 4} := by
    ext x; simp only [cylinderAnnulus, Set.mem_setOf_eq, hr]
  have hz (t r θ : ℝ) : cylinderPoint t r θ = (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3) := by
    apply cylinderCartesianEquiv.injective
    rw [cylinderCartesianEquiv_point, cylinderCartesianEquiv_apply]
    rfl
  have hb := h a ha ha4 F (hu ▸ hF.1) (fun x hx => (hF.2 x (hu ▸ hx)).1) (fun x hx => (hF.2 x (hu ▸ hx)).2) 0
  simpa only [hz, mul_assoc] using hb
