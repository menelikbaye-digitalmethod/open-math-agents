import OMAStatements.S_mo_380248

namespace OMAProof_mo_380248

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_380248
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

private lemma integrable_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] {L : ℝ≥0} {F : E → ℝ} (hF : LipschitzWith L F) :
    Integrable F μ := by
  have hid : Integrable (fun x : E => ‖x‖) μ := (IsGaussian.integrable_id (μ := μ)).norm
  have hbound : Integrable (fun x : E => |F 0| + (L : ℝ) * ‖x‖) μ :=
    (integrable_const _).add (hid.const_mul _)
  refine hbound.mono hF.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hdist : |F x - F 0| ≤ (L : ℝ) * ‖x‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hF.dist_le_mul x 0
  have hle : ‖F x‖ ≤ |F 0| + (L : ℝ) * ‖x‖ := by
    calc
      ‖F x‖ = |F x| := Real.norm_eq_abs _
      _ ≤ |F x - F 0| + |F 0| := by simpa using abs_add_le (F x - F 0) (F 0)
      _ ≤ (L : ℝ) * ‖x‖ + |F 0| := by linarith
      _ = |F 0| + (L : ℝ) * ‖x‖ := by ring
  calc
    ‖F x‖ ≤ |F 0| + (L : ℝ) * ‖x‖ := hle
    _ = ‖|F 0| + (L : ℝ) * ‖x‖‖ := (Real.norm_of_nonneg (by positivity)).symm

private lemma integrable_exp_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (A : ℝ) :
    Integrable (fun x : E => Real.exp (A * ‖x‖)) μ := by
  obtain ⟨C, hC_pos, hC⟩ := IsGaussian.exists_integrable_exp_sq μ
  have hdom : ∀ x : E, Real.exp (A * ‖x‖) ≤
      Real.exp (A ^ 2 / (4 * C)) * Real.exp (C * ‖x‖ ^ 2) := fun x => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Real.sqrt C * ‖x‖ - |A| / (2 * Real.sqrt C)) ^ 2 := sq_nonneg _
    have hC_sq : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt hC_pos.le
    have h1 : A * ‖x‖ ≤ |A| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg x)
    have h2 : |A| * ‖x‖ ≤ C * ‖x‖ ^ 2 + A ^ 2 / (4 * C) := by
      have hC_ne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      have hsq_exp : 0 ≤ C * ‖x‖ ^ 2 - |A| * ‖x‖ + A ^ 2 / (4 * C) := by
        have hid : (Real.sqrt C * ‖x‖ - |A| / (2 * Real.sqrt C)) ^ 2 =
            C * ‖x‖ ^ 2 - |A| * ‖x‖ + A ^ 2 / (4 * C) := by
          rw [sub_sq, mul_pow, Real.sq_sqrt hC_pos.le, div_pow, mul_pow, sq_abs,
            Real.sq_sqrt hC_pos.le]
          field_simp [hC_ne]
          ring
        linarith [hid, hsq]
      linarith
    linarith
  refine (hC.const_mul (Real.exp (A ^ 2 / (4 * C)))).mono
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  exact hdom x

private lemma integrable_exp_mul_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] {L : ℝ≥0} {F : E → ℝ} (hF : LipschitzWith L F) (t : ℝ) :
    Integrable (fun x : E => Real.exp (t * F x)) μ := by
  have hnorm := integrable_exp_mul_norm μ (|t| * (L : ℝ))
  have hdom : ∀ x : E, Real.exp (t * F x) ≤
      Real.exp (|t| * |F 0|) * Real.exp (|t| * (L : ℝ) * ‖x‖) := fun x => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdist : |F x - F 0| ≤ (L : ℝ) * ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hF.dist_le_mul x 0
    have hFx : |F x| ≤ |F 0| + (L : ℝ) * ‖x‖ := by
      calc
        |F x| ≤ |F x - F 0| + |F 0| := by
          simpa using abs_add_le (F x - F 0) (F 0)
        _ ≤ (L : ℝ) * ‖x‖ + |F 0| := by linarith
        _ = |F 0| + (L : ℝ) * ‖x‖ := by ring
    calc
      t * F x ≤ |t * F x| := le_abs_self _
      _ = |t| * |F x| := abs_mul t (F x)
      _ ≤ |t| * (|F 0| + (L : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hFx (abs_nonneg t)
      _ = |t| * |F 0| + |t| * (L : ℝ) * ‖x‖ := by ring
  refine (hnorm.const_mul (Real.exp (|t| * |F 0|))).mono
    (Real.continuous_exp.comp (continuous_const.mul hF.continuous)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  exact hdom x

private lemma pisier_c1_mgf {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (_hS : S.PosSemidef)
    {L : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hFc : ContDiff ℝ 1 F)
    (hFlip : LipschitzWith L F) {σ_eff : ℝ} (_hσ : 0 ≤ σ_eff)
    (hvar : ∀ x : EuclideanSpace ℝ (Fin n),
      Var[fderiv ℝ F x; multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S] ≤ σ_eff ^ 2) :
    ∀ t : ℝ,
      ∫ x, Real.exp (t * (F x - ∫ y, F y ∂multivariateGaussian 0 S))
        ∂multivariateGaussian 0 S ≤
        Real.exp (((Real.pi / 2) * σ_eff) ^ 2 * t ^ 2 / 2) := by
  intro t
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := multivariateGaussian 0 S
  have hμ0 : ∫ x : E, id x ∂μ = 0 := integral_id_multivariateGaussian
  have hF_int : Integrable F μ := integrable_of_lipschitz μ hFlip
  have hExp_pos : ∀ s : ℝ, Integrable (fun x : E => Real.exp (s * F x)) μ :=
    integrable_exp_mul_of_lipschitz μ hFlip
  have hJensen : Real.exp (-t * ∫ y, F y ∂μ) ≤ ∫ y, Real.exp (-t * F y) ∂μ := by
    have heq : -t * ∫ y, F y ∂μ = ∫ y, -t * F y ∂μ := by rw [integral_const_mul]
    rw [heq]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hF_int.const_mul (-t)) (hExp_pos (-t))
  have hProd_le : ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
      ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ) := by
    have h1 : ∀ x : E, Real.exp (t * (F x - ∫ y, F y ∂μ)) =
        Real.exp (t * F x) * Real.exp (-t * ∫ y, F y ∂μ) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [h1, integral_mul_const]
    have h2 : (∫ x, Real.exp (t * F x) ∂μ) * Real.exp (-t * ∫ y, F y ∂μ) ≤
        (∫ x, Real.exp (t * F x) ∂μ) * ∫ y, Real.exp (-t * F y) ∂μ :=
      mul_le_mul_of_nonneg_left hJensen (integral_nonneg fun _ => (Real.exp_pos _).le)
    refine h2.trans_eq ?_
    rw [← integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (t * F x)) (fun y => Real.exp (-t * F y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  let ν : Measure ℝ := ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioc 0 (Real.pi / 2))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)]
    have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [this]
    rw [hpi, ENNReal.ofReal_one]
  let γ : E × E → ℝ → E := fun p θ => (ContinuousLinearMap.rotation θ p).1
  let γ' : E × E → ℝ → E := fun p θ => (ContinuousLinearMap.rotation θ p).2
  have hFTC : ∀ p : E × E, F p.2 - F p.1 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F (γ p θ) (γ' p θ) := fun p => by
    have hderiv_γ : ∀ θ : ℝ, HasDerivAt (γ p) (γ' p θ) θ := fun θ => by
      simp only [γ, γ', ContinuousLinearMap.rotation_apply]
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s • p.1) (-Real.sin θ • p.1) θ :=
        (Real.hasDerivAt_cos θ).smul_const p.1
      have h2 : HasDerivAt (fun s : ℝ => Real.sin s • p.2) (Real.cos θ • p.2) θ :=
        (Real.hasDerivAt_sin θ).smul_const p.2
      exact (h1.add h2).congr_deriv (by simp)
    have hF_diff : Differentiable ℝ F := hFc.differentiable (by norm_num)
    have hderiv_comp : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2),
        HasDerivAt (fun s => F (γ p s)) (fderiv ℝ F (γ p θ) (γ' p θ)) θ := fun θ _ =>
      (hF_diff (γ p θ)).hasFDerivAt.comp_hasDerivAt θ (hderiv_γ θ)
    have hcont : Continuous (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) := by
      have hc1 : Continuous (fun θ => fderiv ℝ F (γ p θ)) :=
        (hFc.continuous_fderiv (by norm_num)).comp (by
          simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop)
      have hc2 : Continuous (γ' p) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      exact hc1.clm_apply hc2
    have h_int : IntervalIntegrable (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) volume 0 (Real.pi / 2) :=
      hcont.intervalIntegrable 0 (Real.pi / 2)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp h_int
    have h0 : γ p 0 = p.1 := by simp [γ, ContinuousLinearMap.rotation_apply]
    have hpi : γ p (Real.pi / 2) = p.2 := by simp [γ, ContinuousLinearMap.rotation_apply]
    rw [h0, hpi] at hsub
    exact hsub.symm
  let a : ℝ := -(Real.pi / 2) * t
  have hpoint_exp : ∀ p : E × E, Real.exp (t * (F p.1 - F p.2)) ≤
      ∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν := fun p => by
    have hcont : Continuous (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) := by
      have hc1 : Continuous (fun θ => fderiv ℝ F (γ p θ)) :=
        (hFc.continuous_fderiv (by norm_num)).comp (by
          simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop)
      have hc2 : Continuous (γ' p) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      exact hc1.clm_apply hc2
    have h_int_ν : Integrable (fun θ => a * fderiv ℝ F (γ p θ) (γ' p θ)) ν := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (|a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖))) (Filter.Eventually.of_forall fun θ => ?_)
      have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ hFlip
      have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        simp only [γ', ContinuousLinearMap.rotation_apply]
        calc
          ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
            ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
          _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
              gcongr
              · exact Real.abs_sin_le_one θ
              · exact Real.abs_cos_le_one θ
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
    have h_int_exp : Integrable (fun θ => Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ))) ν := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (Real.exp (|a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)))) (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ hFlip
      have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        simp only [γ', ContinuousLinearMap.rotation_apply]
        calc
          ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
            ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
          _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
              gcongr
              · exact Real.abs_sin_le_one θ
              · exact Real.abs_cos_le_one θ
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      calc
        a * fderiv ℝ F (γ p θ) (γ' p θ) ≤ |a * fderiv ℝ F (γ p θ) (γ' p θ)| := le_abs_self _
        _ = |a| * |fderiv ℝ F (γ p θ) (γ' p θ)| := abs_mul _ _
        _ ≤ |a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
    have hval : t * (F p.1 - F p.2) = ∫ θ, a * fderiv ℝ F (γ p θ) (γ' p θ) ∂ν := by
      have hI : ∫ θ, fderiv ℝ F (γ p θ) (γ' p θ) ∂ν =
          (2 / Real.pi) * (F p.2 - F p.1) := by
        simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi),
          smul_eq_mul]
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), hFTC p]
      rw [integral_const_mul, hI]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp [a]
      field_simp [hpi]
      ring
    rw [hval]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) h_int_ν h_int_exp
  have hint_prod : Integrable
      (Function.uncurry fun (p : E × E) (θ : ℝ) =>
        Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ))) ((μ.prod μ).prod ν) := by
    let B : E × E → ℝ := fun p =>
      Real.exp (|a| * (L : ℝ) * ‖p.1‖) * Real.exp (|a| * (L : ℝ) * ‖p.2‖)
    have hB_int : Integrable (fun z : (E × E) × ℝ => B z.1) ((μ.prod μ).prod ν) := by
      have hB_prod : Integrable B (μ.prod μ) :=
        (integrable_exp_mul_norm μ (|a| * (L : ℝ))).mul_prod
          (integrable_exp_mul_norm μ (|a| * (L : ℝ)))
      exact hB_prod.comp_fst ν
    have hcont : Continuous (fun z : (E × E) × ℝ =>
        Real.exp (a * fderiv ℝ F (γ z.1 z.2) (γ' z.1 z.2))) := by
      have hγc : Continuous (fun z : (E × E) × ℝ => γ z.1 z.2) := by
        simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop
      have hγ'c : Continuous (fun z : (E × E) × ℝ => γ' z.1 z.2) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      have hDf : Continuous (fun z : (E × E) × ℝ => fderiv ℝ F (γ z.1 z.2)) :=
        (hFc.continuous_fderiv (by norm_num)).comp hγc
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply hγ'c))
    refine hB_int.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨p, θ⟩ => ?_)
    simp only [Function.uncurry, B, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hFlip
    have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      simp only [γ', ContinuousLinearMap.rotation_apply]
      calc
        ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
          ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
        _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
        _ = ‖p.1‖ + ‖p.2‖ := by ring
    calc
      a * fderiv ℝ F (γ p θ) (γ' p θ) ≤ |a * fderiv ℝ F (γ p θ) (γ' p θ)| := le_abs_self _
      _ = |a| * |fderiv ℝ F (γ p θ) (γ' p θ)| := abs_mul _ _
      _ ≤ |a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
      _ = |a| * (L : ℝ) * ‖p.1‖ + |a| * (L : ℝ) * ‖p.2‖ := by ring
  have hLHS_int : Integrable (fun p : E × E => Real.exp (t * (F p.1 - F p.2))) (μ.prod μ) := by
    have heq : (fun p : E × E => Real.exp (t * (F p.1 - F p.2))) =
        fun p => Real.exp (t * F p.1) * Real.exp (-t * F p.2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hExp_pos t).mul_prod (hExp_pos (-t))
  have hRHS_int : Integrable (fun p : E × E =>
      ∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν) (μ.prod μ) :=
    hint_prod.integral_prod_left
  have h_outer : ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ) ≤
      ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν := by
    calc
      ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ)
        ≤ ∫ p : E × E, (∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν) ∂(μ.prod μ) :=
          integral_mono hLHS_int hRHS_int hpoint_exp
      _ = ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν :=
          integral_integral_swap hint_prod
  have h_rot : ∀ θ : ℝ,
      ∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ) =
        ∫ p : E × E, Real.exp (a * fderiv ℝ F p.1 p.2) ∂(μ.prod μ) := fun θ => by
    have hmp := IsGaussian.map_rotation_eq_self (μ := μ) hμ0 θ
    have hmeas : Measurable (ContinuousLinearMap.rotation θ : E × E → E × E) := by fun_prop
    have hc : Continuous (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) := by
      have hDf : Continuous (fun p : E × E => fderiv ℝ F p.1) :=
        (hFc.continuous_fderiv (by norm_num)).comp continuous_fst
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply continuous_snd))
    exact (integral_map hmeas.aemeasurable hc.aestronglyMeasurable).symm.trans (by rw [hmp])
  have h_base_int : Integrable (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) (μ.prod μ) := by
    have hdom : Integrable (fun p : E × E =>
        Real.exp (|a| * (L : ℝ) * ‖p.2‖)) (μ.prod μ) :=
      (integrable_exp_mul_norm μ (|a| * (L : ℝ))).comp_snd μ
    have hc : Continuous (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) := by
      have hDf : Continuous (fun p : E × E => fderiv ℝ F p.1) :=
        (hFc.continuous_fderiv (by norm_num)).comp continuous_fst
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply continuous_snd))
    refine hdom.mono hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hDf : ‖fderiv ℝ F p.1‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hFlip
    calc
      a * fderiv ℝ F p.1 p.2 ≤ |a * fderiv ℝ F p.1 p.2| := le_abs_self _
      _ = |a| * |fderiv ℝ F p.1 p.2| := abs_mul _ _
      _ ≤ |a| * ((L : ℝ) * ‖p.2‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hDf (norm_nonneg _))
      _ = |a| * (L : ℝ) * ‖p.2‖ := by ring
  have h_base_le : ∫ p : E × E, Real.exp (a * fderiv ℝ F p.1 p.2) ∂(μ.prod μ) ≤
      Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by
    rw [integral_prod _ h_base_int]
    have h_inner : ∀ x : E, ∫ y : E, Real.exp (a * fderiv ℝ F x y) ∂μ ≤
        Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := fun x => by
      let Lx : StrongDual ℝ E := fderiv ℝ F x
      have hmap : μ.map Lx = gaussianReal 0 Var[Lx; μ].toNNReal := by
        rw [IsGaussian.map_eq_gaussianReal Lx, IsGaussian.integral_dual]
        change gaussianReal (Lx (∫ x, id x ∂μ)) _ = _
        rw [hμ0, map_zero]
      have hmgf : ∫ y : E, Real.exp (a * Lx y) ∂μ =
          Real.exp ((Var[Lx; μ].toNNReal : ℝ) * a ^ 2 / 2) := by
        change mgf Lx μ a = _
        rw [mgf_gaussianReal hmap a]
        simp
      rw [hmgf]
      refine Real.exp_le_exp.mpr ?_
      have hvar_nn : (Var[Lx; μ].toNNReal : ℝ) = Var[Lx; μ] :=
        Real.coe_toNNReal _ (variance_nonneg _ _)
      rw [hvar_nn]
      have hv : Var[Lx; μ] ≤ σ_eff ^ 2 := hvar x
      nlinarith [sq_nonneg a]
    calc
      ∫ x : E, (∫ y : E, Real.exp (a * fderiv ℝ F x y) ∂μ) ∂μ
        ≤ ∫ _x : E, Real.exp (σ_eff ^ 2 * a ^ 2 / 2) ∂μ :=
          integral_mono h_base_int.integral_prod_left (integrable_const _) h_inner
      _ = Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by simp
  have h_final : ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν ≤
      Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by
    simp_rw [h_rot]
    rw [integral_const, probReal_univ, one_smul]
    exact h_base_le
  refine hProd_le.trans (h_outer.trans (h_final.trans_eq ?_))
  congr 1
  dsimp [a]
  ring

private lemma tail_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    {c : ℝ} (hc : 0 ≤ c) (hmgf : ∀ t : ℝ, ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (c ^ 2 * t ^ 2 / 2))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ X ω} ≤ Real.exp (-u ^ 2 / (2 * c ^ 2)) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      Real.exp_zero]
    exact measureReal_le_one
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let t : ℝ := u / c ^ 2
    have ht : 0 ≤ t := div_nonneg hu (sq_nonneg c)
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) u ht (hX_int t)
    have hm : mgf X μ t ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := hmgf t
    calc
      μ.real {ω | u ≤ X ω} ≤ Real.exp (-t * u) * mgf X μ t := hmarkov
      _ ≤ Real.exp (-t * u) * Real.exp (c ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = Real.exp (-u ^ 2 / (2 * c ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [t]
          field_simp [hc_pos.ne']
          ring

private lemma lipschitz_gaussian_conc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (L : ℝ≥0)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hσ : 0 ≤ σ) (hS : S.PosSemidef)
    (hspec : ∀ v : EuclideanSpace ℝ (Fin n), v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2)
    (hFlip : LipschitzWith L F) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    (∀ t : ℝ,
      ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
        Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      μ.real {x | u ≤ F x - ∫ y, F y ∂μ} ≤
        Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σ ^ 2))) := by
  intro μ
  have hF_int : Integrable F μ := integrable_of_lipschitz μ hFlip
  have hExp_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂μ))) μ := by
    intro t
    have heq : (fun x => Real.exp (t * (F x - ∫ y, F y ∂μ))) =
        fun x => Real.exp (-t * ∫ y, F y ∂μ) * Real.exp (t * F x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_mul_of_lipschitz μ hFlip t).const_mul _
  have hmgf : ∀ t : ℝ, ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
      Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2) := by
    intro t
    let approx : ℕ → ℝ := fun k =>
      Real.exp (2 * |t| * (L : ℝ) / ((k : ℝ) + 1)) *
        Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2)
    have h_step : ∀ k : ℕ, ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤ approx k := fun k => by
      let δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume
      have hg_cd : ContDiff ℝ 1 g := by
        have hinf : ContDiff ℝ (↑(1 : ℕ∞)) g :=
          φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            φ.contDiff_normed hFlip.continuous.locallyIntegrable
        simpa using hinf
      have hg_lip : LipschitzWith L g := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.dist_eq]
        change |convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume x -
            convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume y| ≤
          (L : ℝ) * dist x y
        have h_int_x : Integrable (fun s => φ.normed volume s * F (x - s)) volume := by
          have hc : Continuous (fun s => φ.normed volume s * F (x - s)) :=
            (φ.contDiff_normed (n := 0)).continuous.mul
              (hFlip.continuous.comp (continuous_const.sub continuous_id))
          exact hc.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
        have h_int_y : Integrable (fun s => φ.normed volume s * F (y - s)) volume := by
          have hc : Continuous (fun s => φ.normed volume s * F (y - s)) :=
            (φ.contDiff_normed (n := 0)).continuous.mul
              (hFlip.continuous.comp (continuous_const.sub continuous_id))
          exact hc.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub h_int_x h_int_y]
        have hnorm_le : ‖∫ s, (φ.normed volume s * F (x - s) - φ.normed volume s * F (y - s))‖ ≤
            ∫ s, φ.normed volume s * ((L : ℝ) * dist x y) := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono (h_int_x.sub h_int_y).norm
            (φ.integrable_normed.mul_const _) fun s => ?_
          have hsub : φ.normed volume s * F (x - s) - φ.normed volume s * F (y - s) =
              φ.normed volume s * (F (x - s) - F (y - s)) := by ring
          rw [hsub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed s), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed s)
          have hdist := hFlip.dist_le_mul (x - s) (y - s)
          simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using hdist
        have heq_rhs : ∫ s, φ.normed volume s * ((L : ℝ) * dist x y) = (L : ℝ) * dist x y := by
          rw [integral_mul_const, φ.integral_normed, one_mul]
        rw [← Real.norm_eq_abs]
        exact hnorm_le.trans_eq heq_rhs
      have hg_close : ∀ x : EuclideanSpace ℝ (Fin n), |g x - F x| ≤ (L : ℝ) * δ := fun x => by
        have hball : ∀ z ∈ Metric.ball x φ.rOut, dist (F z) (F x) ≤ (L : ℝ) * δ := fun z hz =>
          (hFlip.dist_le_mul z x).trans
            (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz).le (by positivity))
        simpa [Real.dist_eq, g] using
          φ.dist_normed_convolution_le hFlip.continuous.aestronglyMeasurable hball
      have hg_var : ∀ x : EuclideanSpace ℝ (Fin n),
          Var[fderiv ℝ g x; μ] ≤ ((L : ℝ) * σ) ^ 2 := fun x => by
        let Lx : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fderiv ℝ g x
        let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm Lx
        have hv_norm : ‖v‖ = ‖Lx‖ := by simp [v]
        have hv_eq : (Lx : EuclideanSpace ℝ (Fin n) → ℝ) = fun u => ⟪v, u⟫ := by
          ext u; simp [v]
        change Var[Lx; μ] ≤ ((L : ℝ) * σ) ^ 2
        rw [hv_eq, ← covariance_self (Measurable.aemeasurable (by fun_prop)),
          ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hS]
        swap
        · exact IsGaussian.memLp_two_id
        have hspec_v := hspec v
        have hLx_norm : ‖Lx‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg_lip
        calc
          v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2 := hspec_v
          _ = σ ^ 2 * ‖Lx‖ ^ 2 := by rw [hv_norm]
          _ ≤ σ ^ 2 * (L : ℝ) ^ 2 := by gcongr
          _ = ((L : ℝ) * σ) ^ 2 := by ring
      have hg_mgf := pisier_c1_mgf hS hg_cd hg_lip (mul_nonneg (by positivity) hσ) hg_var t
      have hg_int : Integrable g μ := integrable_of_lipschitz μ hg_lip
      have hint_diff : |∫ y, g y ∂μ - ∫ y, F y ∂μ| ≤ (L : ℝ) * δ := by
        rw [← integral_sub hg_int hF_int]
        calc
          |∫ y, (g y - F y) ∂μ| = ‖∫ y, (g y - F y) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y, ‖g y - F y‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _y, (L : ℝ) * δ ∂μ := by
              refine integral_mono (hg_int.sub hF_int).norm (integrable_const _) fun y => ?_
              rw [Real.norm_eq_abs]
              exact hg_close y
          _ = (L : ℝ) * δ := by simp
      have hdom : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp (t * (F x - ∫ y, F y ∂μ)) ≤
          Real.exp (2 * |t| * (L : ℝ) * δ) * Real.exp (t * (g x - ∫ y, g y ∂μ)) := fun x => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff_x : |(F x - ∫ y, F y ∂μ) - (g x - ∫ y, g y ∂μ)| ≤ 2 * (L : ℝ) * δ := by
          have h1 : (F x - ∫ y, F y ∂μ) - (g x - ∫ y, g y ∂μ) =
              (F x - g x) + (∫ y, g y ∂μ - ∫ y, F y ∂μ) := by ring
          rw [h1]
          calc
            |(F x - g x) + (∫ y, g y ∂μ - ∫ y, F y ∂μ)|
              ≤ |F x - g x| + |∫ y, g y ∂μ - ∫ y, F y ∂μ| := abs_add_le _ _
            _ ≤ (L : ℝ) * δ + (L : ℝ) * δ := add_le_add (by simpa [abs_sub_comm] using hg_close x) hint_diff
            _ = 2 * (L : ℝ) * δ := by ring
        calc
          t * (F x - ∫ y, F y ∂μ) = t * (g x - ∫ y, g y ∂μ) +
              t * ((F x - ∫ y, F y ∂μ) - (g x - ∫ y, g y ∂μ)) := by ring
          _ ≤ t * (g x - ∫ y, g y ∂μ) + |t * ((F x - ∫ y, F y ∂μ) - (g x - ∫ y, g y ∂μ))| := by
              gcongr; exact le_abs_self _
          _ = t * (g x - ∫ y, g y ∂μ) + |t| * |(F x - ∫ y, F y ∂μ) - (g x - ∫ y, g y ∂μ)| := by
              rw [abs_mul]
          _ ≤ t * (g x - ∫ y, g y ∂μ) + |t| * (2 * (L : ℝ) * δ) := by
              gcongr
          _ = 2 * |t| * (L : ℝ) * δ + t * (g x - ∫ y, g y ∂μ) := by ring
      have hg_exp_int : Integrable (fun x => Real.exp (t * (g x - ∫ y, g y ∂μ))) μ := by
        have heq : (fun x => Real.exp (t * (g x - ∫ y, g y ∂μ))) =
            fun x => Real.exp (-t * ∫ y, g y ∂μ) * Real.exp (t * g x) := by
          ext x; rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact (integrable_exp_mul_of_lipschitz μ hg_lip t).const_mul _
      calc
        ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ
          ≤ ∫ x, Real.exp (2 * |t| * (L : ℝ) * δ) * Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ :=
            integral_mono (hExp_int t) (hg_exp_int.const_mul _) hdom
        _ = Real.exp (2 * |t| * (L : ℝ) * δ) * ∫ x, Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ :=
            integral_const_mul _ _
        _ ≤ Real.exp (2 * |t| * (L : ℝ) * δ) *
              Real.exp (((Real.pi / 2) * ((L : ℝ) * σ)) ^ 2 * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hg_mgf (Real.exp_pos _).le
        _ = approx k := by
            dsimp [approx, δ]
            ring_nf
    have htend : Filter.Tendsto approx Filter.atTop
        (nhds (Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2))) := by
      have h0 : Filter.Tendsto (fun k : ℕ => 2 * |t| * (L : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hexp : Filter.Tendsto (fun k : ℕ => Real.exp (2 * |t| * (L : ℝ) / ((k : ℝ) + 1)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (Real.exp ∘ fun k : ℕ => 2 * |t| * (L : ℝ) / ((k : ℝ) + 1))
            Filter.atTop (nhds (Real.exp 0)) :=
          Real.continuous_exp.continuousAt.tendsto.comp h0
        rw [Real.exp_zero] at h1
        exact h1
      simpa using hexp.mul_const (Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2))
    exact ge_of_tendsto htend (Filter.Eventually.of_forall h_step)
  refine ⟨hmgf, fun u hu => ?_⟩
  have htail := tail_of_mgf_bound μ hExp_int (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hσ)
    hmgf hu
  refine htail.trans_eq ?_
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma posSemidef_entry_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {C : ℝ} (hdiag : ∀ i, S i i ≤ C ^ 2) (i j : Fin n) : S i j ≤ C ^ 2 := by
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hv := hS.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hv
  have hsym : S j i = S i j := (hS.1.apply j i).symm
  have hexp : v ⬝ᵥ S *ᵥ v = S i i - 2 * S i j + S j j := by
    simp only [dotProduct, Matrix.mulVec, v, Pi.sub_apply, Pi.single_apply]
    simp [Finset.sum_sub_distrib, sub_mul, mul_sub, hsym]
    ring
  rw [hexp] at hv
  linarith [hdiag i, hdiag j]

private lemma logSumExp_conc {n : ℕ} (w : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (C : ℝ)
    (hC : 0 < C) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i ≤ C ^ 2) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    (∀ t : ℝ,
      ∫ x, Real.exp (t * (logSumExp w x - ∫ y, logSumExp w y ∂μ)) ∂μ ≤
        Real.exp (((Real.pi / 2) * C) ^ 2 * t ^ 2 / 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      μ.real {x | u ≤ |logSumExp w x - ∫ y, logSumExp w y ∂μ|} ≤
        2 * Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * C ^ 2))) ∧
    (∀ t : ℝ, 1 ≤ t ∨ t ≤ 0 →
      ∫ x, Real.exp (t * logSumExp w x) ∂μ ≤ Real.exp (C ^ 2 * t ^ 2 / 2)) := by
  intro μ
  have hZ_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ∑ i : Fin n, w i * Real.exp (x i) := fun x => by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : (∑ i : Fin n, w i) = 0 := by simp [h]
      linarith
    have hpos_i : ∃ i : Fin n, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_i
    refine lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos (x i₀))) ?_
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) (Real.exp_pos (x i)).le)
      (Finset.mem_univ i₀)
  have hFc : ContDiff ℝ 1 (logSumExp w) := by
    unfold logSumExp
    refine ContDiff.log ?_ fun x => (hZ_pos x).ne'
    refine ContDiff.sum fun i _ => ?_
    have hproj_cd : ContDiff ℝ 1 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => w i * Real.exp ((EuclideanSpace.proj i) x))
    exact contDiff_const.mul (Real.contDiff_exp.comp hproj_cd)
  have hfderiv : ∀ x v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (logSumExp w) x v =
        ∑ i : Fin n, (w i * Real.exp (x i) / ∑ j, w j * Real.exp (x j)) * v i := fun x v => by
    let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ∑ i : Fin n, w i * Real.exp (z i)
    have hZ_has : HasFDerivAt Z
        (∑ i : Fin n, (w i * Real.exp (x i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (z i))
          (Real.exp (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
        change HasFDerivAt (Real.exp ∘ fun z : EuclideanSpace ℝ (Fin n) => z i) _ x
        exact (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hproj
      simpa [smul_smul] using hexp.const_mul (w i)
    have hlog : HasFDerivAt (logSumExp w) ((Z x)⁻¹ •
        ∑ i : Fin n, (w i * Real.exp (x i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
      hZ_has.log (hZ_pos x).ne'
    rw [hlog.fderiv]
    simp only [smul_apply, _root_.sum_apply, smul_eq_mul, Finset.mul_sum, EuclideanSpace.coe_proj]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Z]
    ring
  have hFlip : LipschitzWith 1 (logSumExp w) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hFc.differentiable (by norm_num)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, hfderiv x v, Real.norm_eq_abs]
    let Zx := ∑ j : Fin n, w j * Real.exp (x j)
    have hZx : 0 < Zx := hZ_pos x
    calc
      |∑ i : Fin n, (w i * Real.exp (x i) / Zx) * v i|
        ≤ ∑ i : Fin n, |(w i * Real.exp (x i) / Zx) * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, (w i * Real.exp (x i) / Zx) * |v i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le)]
      _ ≤ ∑ i : Fin n, (w i * Real.exp (x i) / Zx) * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      _ = (∑ i : Fin n, w i * Real.exp (x i) / Zx) * ‖v‖ := by rw [← Finset.sum_mul]
      _ = ‖v‖ := by
          rw [← Finset.sum_div, div_self hZx.ne', one_mul]
  have hvar : ∀ x : EuclideanSpace ℝ (Fin n), Var[fderiv ℝ (logSumExp w) x; μ] ≤ C ^ 2 := fun x => by
    let Zx := ∑ j : Fin n, w j * Real.exp (x j)
    have hZx : 0 < Zx := hZ_pos x
    let π : Fin n → ℝ := fun i => w i * Real.exp (x i) / Zx
    have hπ0 : ∀ i, 0 ≤ π i := fun i => div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le
    have hπ1 : ∑ i, π i = 1 := by
      simp only [π, ← Finset.sum_div]
      exact div_self hZx.ne'
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 π
    have hv_coord : ∀ i : Fin n, v.ofLp i = π i := fun _ => rfl
    have hv_eq : (fderiv ℝ (logSumExp w) x : EuclideanSpace ℝ (Fin n) → ℝ) = fun u => ⟪v, u⟫ := by
      ext u
      rw [hfderiv x u]
      simp only [PiLp.inner_apply, hv_coord, mul_comm]
      rfl
    change Var[fderiv ℝ (logSumExp w) x; μ] ≤ C ^ 2
    rw [hv_eq, ← covariance_self (Measurable.aemeasurable (by fun_prop)),
      ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hS]
    swap
    · exact IsGaussian.memLp_two_id
    simp only [dotProduct, Matrix.mulVec, hv_coord, Finset.mul_sum]
    calc
      ∑ i : Fin n, ∑ j : Fin n, π i * (S i j * π j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, π i * (C ^ 2 * π j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hSij := posSemidef_entry_le hS hdiag i j
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSij (hπ0 j)) (hπ0 i)
      _ = C ^ 2 * (∑ i : Fin n, π i) * (∑ j : Fin n, π j) := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, π i * (C ^ 2 * π j) =
              (π i * C ^ 2) * ∑ j : Fin n, π j := fun i => by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
          simp_rw [hrow, ← Finset.sum_mul]
          ring
      _ = C ^ 2 := by rw [hπ1]; ring
  have hmgf := pisier_c1_mgf hS hFc hFlip hC.le hvar
  have hExp_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * (logSumExp w x - ∫ y, logSumExp w y ∂μ))) μ := by
    intro t
    have heq : (fun x => Real.exp (t * (logSumExp w x - ∫ y, logSumExp w y ∂μ))) =
        fun x => Real.exp (-t * ∫ y, logSumExp w y ∂μ) * Real.exp (t * logSumExp w x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_mul_of_lipschitz μ hFlip t).const_mul _
  refine ⟨hmgf, fun u hu => ?_, fun t ht => ?_⟩
  · have hsub : {x : EuclideanSpace ℝ (Fin n) | u ≤ |logSumExp w x - ∫ y, logSumExp w y ∂μ|} ⊆
        {x | u ≤ logSumExp w x - ∫ y, logSumExp w y ∂μ} ∪
          {x | u ≤ -(logSumExp w x - ∫ y, logSumExp w y ∂μ)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
      rcases le_abs.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h1 := tail_of_mgf_bound μ hExp_int (mul_nonneg (by positivity) hC.le) hmgf hu
    have hExp_neg : ∀ s : ℝ, Integrable (fun x => Real.exp (s * -(logSumExp w x - ∫ y, logSumExp w y ∂μ))) μ := by
      intro s
      have heq : (fun x => Real.exp (s * -(logSumExp w x - ∫ y, logSumExp w y ∂μ))) =
          fun x => Real.exp ((-s) * (logSumExp w x - ∫ y, logSumExp w y ∂μ)) := by
        ext x; ring_nf
      rw [heq]; exact hExp_int (-s)
    have hmgf_neg : ∀ s : ℝ, ∫ x, Real.exp (s * -(logSumExp w x - ∫ y, logSumExp w y ∂μ)) ∂μ ≤
        Real.exp (((Real.pi / 2) * C) ^ 2 * s ^ 2 / 2) := by
      intro s
      have heq : (fun x => Real.exp (s * -(logSumExp w x - ∫ y, logSumExp w y ∂μ))) =
          fun x => Real.exp ((-s) * (logSumExp w x - ∫ y, logSumExp w y ∂μ)) := by
        ext x; ring_nf
      rw [heq]
      refine (hmgf (-s)).trans_eq ?_
      ring_nf
    have h2 := tail_of_mgf_bound μ hExp_neg (mul_nonneg (by positivity) hC.le) hmgf_neg hu
    have hunion : μ.real {x | u ≤ |logSumExp w x - ∫ y, logSumExp w y ∂μ|} ≤
        μ.real {x | u ≤ logSumExp w x - ∫ y, logSumExp w y ∂μ} +
          μ.real {x | u ≤ -(logSumExp w x - ∫ y, logSumExp w y ∂μ)} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have heq_exp : Real.exp (-u ^ 2 / (2 * ((Real.pi / 2) * C) ^ 2)) =
        Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * C ^ 2)) := by
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    linarith [hunion, h1, h2, heq_exp]
  · have h_point : ∀ x : EuclideanSpace ℝ (Fin n),
        Real.exp (t * logSumExp w x) ≤ ∑ i : Fin n, w i * Real.exp (t * x i) := fun x => by
      have hZ : 0 < ∑ i : Fin n, w i * Real.exp (x i) := hZ_pos x
      have hlhs : Real.exp (t * logSumExp w x) = (∑ i : Fin n, w i * Real.exp (x i)) ^ t := by
        unfold logSumExp
        rw [mul_comm, Real.rpow_def_of_pos hZ]
      rw [hlhs]
      rcases ht with ht1 | ht0
      · have hconv := (convexOn_rpow ht1).map_sum_le (t := Finset.univ) (w := w)
          (p := fun i => Real.exp (x i)) (fun i _ => hw0 i) hw1
          (fun i _ => Set.mem_Ici.mpr (Real.exp_pos _).le)
        simp only [smul_eq_mul] at hconv
        refine hconv.trans_eq ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_mul, mul_comm (x i) t]
      · by_cases ht0' : t = 0
        · subst ht0'; simp [hw1]
        · let Zx := ∑ i : Fin n, w i * Real.exp (x i)
          have hZx : 0 < Zx := hZ
          have h_inv : 1 ≤ ∑ i : Fin n, w i * (Real.exp (x i) / Zx) ^ t := by
            have hterm : ∀ i : Fin n, 1 + t * (Real.exp (x i) / Zx - 1) ≤
                (Real.exp (x i) / Zx) ^ t := fun i => by
              have hy : 0 < Real.exp (x i) / Zx := div_pos (Real.exp_pos _) hZx
              have hlog := Real.log_le_sub_one_of_pos hy
              have hmul : t * (Real.exp (x i) / Zx - 1) ≤ t * Real.log (Real.exp (x i) / Zx) :=
                mul_le_mul_of_nonpos_left hlog ht0
              have hexp := Real.add_one_le_exp (t * Real.log (Real.exp (x i) / Zx))
              rw [add_comm, mul_comm] at hexp
              rw [← Real.rpow_def_of_pos hy] at hexp
              linarith
            have hsum_ge : ∑ i : Fin n, w i * (1 + t * (Real.exp (x i) / Zx - 1)) ≤
                ∑ i : Fin n, w i * (Real.exp (x i) / Zx) ^ t :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw0 i)
            have hsum_eq : ∑ i : Fin n, w i * (1 + t * (Real.exp (x i) / Zx - 1)) = 1 := by
              have h1 : ∑ i : Fin n, w i * (1 + t * (Real.exp (x i) / Zx - 1)) =
                  (∑ i, w i) + t * ((∑ i, w i * Real.exp (x i)) / Zx - ∑ i, w i) := by
                have hpt : ∀ i : Fin n, w i * (1 + t * (Real.exp (x i) / Zx - 1)) =
                    w i + t * (w i * Real.exp (x i) / Zx) - t * w i := fun i => by ring
                simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.sum_div]
                ring
              rw [h1, hw1, show (∑ i : Fin n, w i * Real.exp (x i)) = Zx from rfl, div_self hZx.ne']
              ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left h_inv (Real.rpow_pos_of_pos hZx t).le
          rw [mul_one, Finset.mul_sum] at hmul
          refine hmul.trans_eq ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_left_comm, ← Real.mul_rpow hZx.le (div_nonneg (Real.exp_pos _).le hZx.le),
            mul_div_cancel₀ _ hZx.ne', ← Real.exp_mul, mul_comm (x i) t]
    have h_int_x : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (t * x i)) μ := by
      intro i
      have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
      have heq : (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (t * x i)) =
          (fun u : ℝ => Real.exp (t * u)) ∘ (fun x => x i) := rfl
      rw [heq, ← integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable, hmp.map_eq]
      exact integrable_exp_mul_gaussianReal t
    have h_int_sum : Integrable (fun x => ∑ i : Fin n, w i * Real.exp (t * x i)) μ :=
      integrable_finsetSum Finset.univ fun i _ => (h_int_x i).const_mul (w i)
    have h_int_lhs : Integrable (fun x => Real.exp (t * logSumExp w x)) μ :=
      integrable_exp_mul_of_lipschitz μ hFlip t
    calc
      ∫ x, Real.exp (t * logSumExp w x) ∂μ
        ≤ ∫ x, ∑ i : Fin n, w i * Real.exp (t * x i) ∂μ :=
          integral_mono h_int_lhs h_int_sum h_point
      _ = ∑ i : Fin n, w i * ∫ x, Real.exp (t * x i) ∂μ := by
          rw [integral_finsetSum _ fun i _ => (h_int_x i).const_mul _]
          refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ ≤ ∑ i : Fin n, w i * Real.exp (C ^ 2 * t ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
          have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
          have hmgf_i : ∫ x, Real.exp (t * x i) ∂μ =
              Real.exp (((S i i).toNNReal : ℝ) * t ^ 2 / 2) := by
            change mgf (fun x => x i) μ t = _
            rw [mgf_gaussianReal hmp.map_eq t]
            simp
          rw [hmgf_i]
          refine Real.exp_le_exp.mpr ?_
          have hSii : ((S i i).toNNReal : ℝ) ≤ C ^ 2 := by
            rw [Real.coe_toNNReal _ hS.diag_nonneg]
            exact hdiag i
          nlinarith [sq_nonneg t]
      _ = Real.exp (C ^ 2 * t ^ 2 / 2) := by rw [← Finset.sum_mul, hw1, one_mul]

end OMAProof_mo_380248

theorem OMA.solution : type_of% @OMA.S_mo_380248.main := by
  refine ⟨?_, ?_⟩
  · intro n w S C hC hw0 hw1 hS hdiag
    exact OMAProof_mo_380248.logSumExp_conc w S C hC hw0 hw1 hS hdiag
  · intro n S σ L F hσ hS hspec hFlip
    exact OMAProof_mo_380248.lipschitz_gaussian_conc S σ L F hσ hS hspec hFlip
