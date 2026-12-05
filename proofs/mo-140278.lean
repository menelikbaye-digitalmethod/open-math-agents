import OMAStatements.S_mo_140278

namespace OMA.P_mo_140278

open MeasureTheory ProbabilityTheory Complex Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  have h1 : Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
    have hle : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    have hmul : Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos b).le
    have hexp : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    linarith [hexp]
  have h0 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  calc Real.exp b - Real.exp a
      ≤ (b - a) * Real.exp b := h1
    _ ≤ (b - a) * (Real.exp a + Real.exp b) := by
        gcongr
        linarith [Real.exp_pos a]

private lemma integrable_exp_mul_dual {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] (ν : Measure W) [IsGaussian ν]
    (g : StrongDual ℝ W) (t : ℝ) :
    Integrable (fun x => Real.exp (t * g x)) ν := by
  have hmap : ν.map g = gaussianReal (ν[g]) (Var[g; ν]).toNNReal :=
    IsGaussian.map_eq_gaussianReal g
  have hint : Integrable (fun y : ℝ => Real.exp (t * y)) (ν.map g) := by
    rw [hmap]
    exact integrable_exp_mul_gaussianReal t
  exact (integrable_map_measure (by fun_prop) g.continuous.aemeasurable).mp hint

private lemma integral_dual_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (hmean : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) :
    ν[g] = 0 := by
  rw [IsGaussian.integral_dual g, hmean, map_zero]

private lemma variance_dual_eq_integral_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (hmean : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) :
    Var[g; ν] = ∫ x, (g x) ^ 2 ∂ν := by
  rw [variance_eq_integral g.continuous.aemeasurable, integral_dual_eq_zero ν hmean g]
  simp

private lemma mgf_dual_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (hmean : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) (t : ℝ) :
    ∫ x, Real.exp (t * g x) ∂ν = Real.exp ((∫ x, (g x) ^ 2 ∂ν) * t ^ 2 / 2) := by
  have hmgf := mgf_gaussianReal (IsGaussian.map_eq_gaussianReal (μ := ν) g) t
  rw [integral_dual_eq_zero ν hmean g, variance_dual_eq_integral_sq ν hmean g] at hmgf
  have hnn : (∫ x, (g x) ^ 2 ∂ν).toNNReal = ∫ x, (g x) ^ 2 ∂ν :=
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)
  simpa [mgf, hnn, mul_comm t] using hmgf

private lemma integral_cexp_dual_add_I_dual {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (hmean : (∫ x, x ∂ν) = 0)
    (g₁ g₂ : StrongDual ℝ W) :
    ∫ x, cexp ((g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν =
      cexp (((∫ x, (g₁ x) ^ 2 ∂ν : ℝ) : ℂ) / 2 + I * ((∫ x, g₁ x * g₂ x ∂ν : ℝ) : ℂ) -
        ((∫ x, (g₂ x) ^ 2 ∂ν : ℝ) : ℂ) / 2) := by
  let w₁ : W → ℝ := fun x => 1 + Real.cos (g₂ x)
  let w₂ : W → ℝ := fun x => 1 + Real.sin (g₂ x)
  have hw₁_nonneg : ∀ x, 0 ≤ w₁ x := fun x => by linarith [Real.neg_one_le_cos (g₂ x)]
  have hw₁_le : ∀ x, w₁ x ≤ 2 := fun x => by linarith [Real.cos_le_one (g₂ x)]
  have hw₂_nonneg : ∀ x, 0 ≤ w₂ x := fun x => by linarith [Real.neg_one_le_sin (g₂ x)]
  have hw₂_le : ∀ x, w₂ x ≤ 2 := fun x => by linarith [Real.sin_le_one (g₂ x)]
  let μ₁ : Measure W := ν.withDensity (fun x => ENNReal.ofReal (w₁ x))
  let μ₂ : Measure W := ν.withDensity (fun x => ENNReal.ofReal (w₂ x))
  have hint_w_exp : ∀ (w : W → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) →
      ∀ t : ℝ, Integrable (fun x => Real.exp (t * g₁ x)) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    intro w hw_m hw0 hw2 t
    refine (integrable_withDensity_iff_integrable_smul₀
      hw_m.real_toNNReal.aemeasurable).mpr ?_
    refine ((integrable_exp_mul_dual ν g₁ t).const_mul 2).mono' ?_ ?_
    · exact ((hw_m.real_toNNReal.coe_nnreal_real).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards with x
      have hx0 : (0 : ℝ) ≤ (Real.toNNReal (w x) : ℝ) := NNReal.coe_nonneg _
      rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
      rw [Real.coe_toNNReal _ (hw0 x)]
      gcongr
      exact hw2 x
  have hexpSet_ν : integrableExpSet g₁ ν = Set.univ := by
    ext t
    simpa [integrableExpSet] using integrable_exp_mul_dual ν g₁ t
  have hexpSet_μ₁ : integrableExpSet g₁ μ₁ = Set.univ := by
    ext t
    simpa [integrableExpSet] using hint_w_exp w₁ (by fun_prop) hw₁_nonneg hw₁_le t
  have hexpSet_μ₂ : integrableExpSet g₁ μ₂ = Set.univ := by
    ext t
    simpa [integrableExpSet] using hint_w_exp w₂ (by fun_prop) hw₂_nonneg hw₂_le t
  let F : ℂ → ℂ := fun z =>
    (complexMGF g₁ μ₁ z - complexMGF g₁ ν z) + I * (complexMGF g₁ μ₂ z - complexMGF g₁ ν z)
  let G : ℂ → ℂ := fun z =>
    cexp (z ^ 2 * ((∫ x, (g₁ x) ^ 2 ∂ν : ℝ) : ℂ) / 2 +
      I * z * ((∫ x, g₁ x * g₂ x ∂ν : ℝ) : ℂ) -
      ((∫ x, (g₂ x) ^ 2 ∂ν : ℝ) : ℂ) / 2)
  have hF_an : AnalyticOnNhd ℂ F Set.univ := by
    have h0 : AnalyticOnNhd ℂ (complexMGF g₁ ν) Set.univ := by
      simpa [hexpSet_ν] using (analyticOnNhd_complexMGF (X := g₁) (μ := ν))
    have h1 : AnalyticOnNhd ℂ (complexMGF g₁ μ₁) Set.univ := by
      simpa [hexpSet_μ₁] using (analyticOnNhd_complexMGF (X := g₁) (μ := μ₁))
    have h2 : AnalyticOnNhd ℂ (complexMGF g₁ μ₂) Set.univ := by
      simpa [hexpSet_μ₂] using (analyticOnNhd_complexMGF (X := g₁) (μ := μ₂))
    exact (h1.sub h0).add (analyticOnNhd_const.mul (h2.sub h0))
  have hG_an : AnalyticOnNhd ℂ G Set.univ := by
    refine AnalyticOnNhd.cexp ?_
    refine ((((analyticOnNhd_id.pow 2).mul analyticOnNhd_const).div
      analyticOnNhd_const (fun _ _ => by norm_num)).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul analyticOnNhd_const)).sub
      (analyticOnNhd_const.div analyticOnNhd_const (fun _ _ => by norm_num))
  have hF_eq : ∀ z : ℂ, F z = ∫ x, cexp (z * (g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν := by
    intro z
    have hint_cexp : Integrable (fun x => cexp (z * (g₁ x : ℂ))) ν := by
      refine (integrable_exp_mul_dual ν g₁ z.re).mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Complex.norm_exp]
      simp [mul_re]
    have hint_w_cexp : ∀ (w : W → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) →
        Integrable (fun x => (w x : ℂ) * cexp (z * (g₁ x : ℂ))) ν := by
      intro w hw_m hw0 hw2
      refine (hint_cexp.norm.const_mul 2).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp hw_m).aestronglyMeasurable.mul
          hint_cexp.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
        gcongr
        exact hw2 x
    have hc1 : complexMGF g₁ μ₁ z = ∫ x, (w₁ x : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      simp only [complexMGF, μ₁]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw₁_nonneg x), Complex.real_smul]
    have hc2 : complexMGF g₁ μ₂ z = ∫ x, (w₂ x : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      simp only [complexMGF, μ₂]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw₂_nonneg x), Complex.real_smul]
    have hsub1 : complexMGF g₁ μ₁ z - complexMGF g₁ ν z =
        ∫ x, (Real.cos (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      rw [hc1, complexMGF, ← integral_sub (hint_w_cexp w₁ (by fun_prop) hw₁_nonneg hw₁_le) hint_cexp]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [w₁, add_mul]
    have hsub2 : complexMGF g₁ μ₂ z - complexMGF g₁ ν z =
        ∫ x, (Real.sin (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      rw [hc2, complexMGF, ← integral_sub (hint_w_cexp w₂ (by fun_prop) hw₂_nonneg hw₂_le) hint_cexp]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [w₂, add_mul]
    have hint_c : Integrable (fun x => (Real.cos (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ))) ν := by
      refine ((hint_w_cexp w₁ (by fun_prop) hw₁_nonneg hw₁_le).sub hint_cexp).congr ?_
      filter_upwards with x; simp [w₁, add_mul]
    have hint_s : Integrable (fun x => I * ((Real.sin (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)))) ν := by
      refine (((hint_w_cexp w₂ (by fun_prop) hw₂_nonneg hw₂_le).sub hint_cexp).const_mul I).congr ?_
      filter_upwards with x; simp [w₂, add_mul]
    dsimp only [F]
    rw [hsub1, hsub2, ← integral_const_mul, ← integral_add hint_c hint_s]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Complex.exp_add, mul_comm I (g₂ x : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hFG_imag : ∀ t : ℝ, F ((t : ℂ) * I) = G ((t : ℂ) * I) := by
    intro t
    rw [hF_eq]
    let L : StrongDual ℝ W := t • g₁ + g₂
    have hL : ∫ x, cexp ((t : ℂ) * I * (g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν =
        charFunDual ν L := by
      simp only [charFunDual_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [L, add_apply, smul_apply, smul_eq_mul,
        ofReal_add, ofReal_mul]
      ring
    rw [hL, IsGaussian.charFunDual_eq, integral_complex_ofReal,
      integral_dual_eq_zero ν hmean L, variance_dual_eq_integral_sq ν hmean L]
    have hLsq : ∫ x, (L x) ^ 2 ∂ν =
        t ^ 2 * ∫ x, (g₁ x) ^ 2 ∂ν + 2 * t * ∫ x, g₁ x * g₂ x ∂ν + ∫ x, (g₂ x) ^ 2 ∂ν := by
      have hg1_2 : MemLp (fun x => (g₁ x) ^ 2) 1 ν := by
        simpa [memLp_one_iff_integrable] using (IsGaussian.memLp_dual ν g₁ 2 (by simp)).integrable_sq
      have hg2_2 : MemLp (fun x => (g₂ x) ^ 2) 1 ν := by
        simpa [memLp_one_iff_integrable] using (IsGaussian.memLp_dual ν g₂ 2 (by simp)).integrable_sq
      have hg12 : Integrable (fun x => g₁ x * g₂ x) ν :=
        (IsGaussian.memLp_dual ν g₁ 2 (by simp)).integrable_mul
          (IsGaussian.memLp_dual ν g₂ 2 (by simp))
      have h_id : (fun x => (L x) ^ 2) = fun x =>
          t ^ 2 * (g₁ x) ^ 2 + (2 * t * (g₁ x * g₂ x) + (g₂ x) ^ 2) := by
        ext x
        simp only [L, add_apply, smul_apply, smul_eq_mul]
        ring
      have i1 : Integrable (fun x => t ^ 2 * (g₁ x) ^ 2) ν := (hg1_2.integrable le_rfl).const_mul _
      have i2 : Integrable (fun x => 2 * t * (g₁ x * g₂ x)) ν := hg12.const_mul _
      have i3 : Integrable (fun x => (g₂ x) ^ 2) ν := hg2_2.integrable le_rfl
      have i23 : Integrable (fun x => 2 * t * (g₁ x * g₂ x) + (g₂ x) ^ 2) ν := i2.add i3
      rw [h_id, integral_add i1 i23, integral_add i2 i3,
        integral_const_mul, integral_const_mul]
      ring
    dsimp only [G]
    rw [hLsq]
    push_cast
    simp only [zero_mul, zero_sub]
    congr 1
    rw [show ((t : ℂ) * I) ^ 2 = (t : ℂ) ^ 2 * I ^ 2 by ring,
      show I * ((t : ℂ) * I) = (t : ℂ) * I ^ 2 by ring, I_sq]
    ring
  have hFG_eq : F = G := by
    ext z
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF_an hG_an
      isPreconnected_univ (z₀ := (0 : ℂ)) (Set.mem_univ 0) ?_ (Set.mem_univ z)
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I, ?_, fun n => hFG_imag _⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hct := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const I
      simpa using hct
    · exact Set.mem_compl_singleton_iff.mpr
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
  have h1 : F 1 = G 1 := congrFun hFG_eq 1
  rw [hF_eq 1] at h1
  simpa [G] using h1

private lemma subset_cameronMartin_of_fullMeasure_inter {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] :
    (⋂ L ∈ {L : Submodule ℝ W | MeasurableSet (L : Set W) ∧ ν (L : Set W) = 1},
        (L : Set W)) ⊆
      {h : W | ∃ C : ℝ, ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν} := by
  intro h hh
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hnot
  have hstep : ∀ n : ℕ, ∃ f : StrongDual ℝ W, f h = 1 ∧ ∫ x, (f x) ^ 2 ∂ν ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    obtain ⟨f₀, hf₀⟩ := hnot ((4 : ℝ) ^ (n + 1))
    have hint_nonneg : 0 ≤ ∫ x, (f₀ x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have h4_pos : 0 ≤ (4 : ℝ) ^ (n + 1) := by positivity
    have hf₀_sq_pos : 0 < (f₀ h) ^ 2 := lt_of_le_of_lt (mul_nonneg h4_pos hint_nonneg) hf₀
    have hf₀_ne : f₀ h ≠ 0 := fun hz => by simp [hz] at hf₀_sq_pos
    refine ⟨(f₀ h)⁻¹ • f₀, ?_, ?_⟩
    · simp [inv_mul_cancel₀ hf₀_ne]
    · have h_int : ∫ x, (((f₀ h)⁻¹ • f₀) x) ^ 2 ∂ν = (f₀ h)⁻¹ ^ 2 * ∫ x, (f₀ x) ^ 2 ∂ν := by
        simp only [smul_apply, smul_eq_mul, mul_pow]
        exact integral_const_mul _ _
      rw [h_int, inv_pow]
      have hdiv : ∫ x, (f₀ x) ^ 2 ∂ν < (f₀ h) ^ 2 / (4 : ℝ) ^ (n + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      calc ((f₀ h) ^ 2)⁻¹ * ∫ x, (f₀ x) ^ 2 ∂ν
          ≤ ((f₀ h) ^ 2)⁻¹ * ((f₀ h) ^ 2 / (4 : ℝ) ^ (n + 1)) := by gcongr
        _ = ((4 : ℝ) ^ (n + 1))⁻¹ := by field_simp
        _ ≤ ((4 : ℝ) ^ n)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
        _ = (1 / 4 : ℝ) ^ n := by simp [one_div]
  choose f_seq hf_h hf_L2 using hstep
  let L : Submodule ℝ W :=
    { carrier := {x : W | Tendsto (fun n => f_seq n x) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simpa [map_add] using hx.add hy
      smul_mem' := fun c _ hx => by simpa [map_smul, smul_eq_mul] using hx.const_mul c }
  have hL_meas : MeasurableSet (L : Set W) :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) (fun n => (f_seq n).continuous.measurable)
  have hL_prob : ν (L : Set W) = 1 := by
    have h_aem : ∀ n : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((f_seq n x) ^ 2)) ν := fun n =>
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
    have h_lin_eq : ∫⁻ x, (∑' n, ENNReal.ofReal ((f_seq n x) ^ 2)) ∂ν =
        ∑' n, ∫⁻ x, ENNReal.ofReal ((f_seq n x) ^ 2) ∂ν :=
      lintegral_tsum h_aem
    have h_term : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal ((f_seq n x) ^ 2) ∂ν ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
      intro n
      have hint_sq : Integrable (fun x => (f_seq n x) ^ 2) ν :=
        (IsGaussian.memLp_dual ν (f_seq n) 2 (by simp)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hf_L2 n)
    have h_sum_lt : (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) < ⊤ := by
      have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    have h_lin_lt : ∫⁻ x, (∑' n, ENNReal.ofReal ((f_seq n x) ^ 2)) ∂ν < ⊤ :=
      lt_of_le_of_lt (h_lin_eq ▸ ENNReal.tsum_le_tsum h_term) h_sum_lt
    have h_ae_lt : ∀ᵐ x ∂ν, ∑' n, ENNReal.ofReal ((f_seq n x) ^ 2) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum h_aem) h_lin_lt.ne
    have h_ae_mem : ∀ᵐ x ∂ν, x ∈ (L : Set W) := by
      filter_upwards [h_ae_lt] with x hx
      have hsum_nn : Summable (fun n : ℕ => ((f_seq n x) ^ 2).toNNReal) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]
        exact hx.ne
      have hsum_r : Summable (fun n : ℕ => (f_seq n x) ^ 2) := by
        simpa [Real.coe_toNNReal _ (sq_nonneg _)] using NNReal.summable_coe.mpr hsum_nn
      have hsq_tend : Tendsto (fun n : ℕ => (f_seq n x) ^ 2) atTop (𝓝 0) :=
        hsum_r.tendsto_atTop_zero
      have habs : Tendsto (fun n : ℕ => |f_seq n x|) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
    have hcompl : ν (L : Set W)ᶜ = 0 := ae_iff.mp h_ae_mem
    exact (prob_compl_eq_zero_iff hL_meas).mp hcompl
  have hhL : h ∈ (L : Set W) := Set.mem_iInter₂.mp hh L ⟨hL_meas, hL_prob⟩
  have h10 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simp [L, hf_h] at hhL
  exact one_ne_zero (tendsto_const_nhds_iff.mp h10)

private lemma cameronMartin_subset_fullMeasure_inter {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (hmean : (∫ x, x ∂ν) = 0) :
    {h : W | ∃ C : ℝ, ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν} ⊆
      ⋂ L ∈ {L : Submodule ℝ W | MeasurableSet (L : Set W) ∧ ν (L : Set W) = 1},
        (L : Set W) := by
  intro h ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC : ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν := fun f =>
    (hC₀ f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _))
  let toLpDual : StrongDual ℝ W →ₗ[ℝ] Lp ℝ 2 ν := StrongDual.toLpₗ ν 2
  have hmemLp_id : MemLp (id : W → W) 2 ν := IsGaussian.memLp_two_id
  have htoLp_apply : ∀ f : StrongDual ℝ W,
      toLpDual f = MemLp.toLp f (hmemLp_id.continuousLinearMap_comp f) := fun f =>
    StrongDual.toLpₗ_apply hmemLp_id f
  have hcoe_eq : ∀ f : StrongDual ℝ W, (toLpDual f : W → ℝ) =ᵐ[ν] f := fun f => by
    rw [htoLp_apply f]
    exact (hmemLp_id.continuousLinearMap_comp f).coeFn_toLp
  have hnorm_sq : ∀ f : StrongDual ℝ W, ‖toLpDual f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
    intro f
    rw [← real_inner_self_eq_norm_sq (toLpDual f), MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_eq f] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  let S : Submodule ℝ (Lp ℝ 2 ν) := LinearMap.range toLpDual
  let K : Submodule ℝ (Lp ℝ 2 ν) := S.topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have hφ₀_wd : ∀ {f₁ f₂ : StrongDual ℝ W}, toLpDual f₁ = toLpDual f₂ → f₁ h = f₂ h := by
    intro f₁ f₂ heq
    have hzero : toLpDual (f₁ - f₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hint0 : ∫ x, ((f₁ - f₂) x) ^ 2 ∂ν = 0 := by
      rw [← hnorm_sq (f₁ - f₂), hzero, norm_zero, sq, mul_zero]
    have hsq0 : (f₁ h - f₂ h) ^ 2 ≤ 0 := by
      have := hC (f₁ - f₂)
      rw [hint0, mul_zero] at this
      exact this
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  let φ₀Fun : S → ℝ := fun u => (Classical.choose u.2) h
  have hφ₀_apply : ∀ f : StrongDual ℝ W,
      φ₀Fun ⟨toLpDual f, ⟨f, rfl⟩⟩ = f h := fun f =>
    hφ₀_wd (Classical.choose_spec (⟨f, rfl⟩ : toLpDual f ∈ LinearMap.range toLpDual))
  let φ₀Lin : S →ₗ[ℝ] ℝ :=
    { toFun := φ₀Fun
      map_add' := by
        rintro ⟨u, f₁, rfl⟩ ⟨v, f₂, rfl⟩
        have hadd : (⟨toLpDual f₁, ⟨f₁, rfl⟩⟩ + ⟨toLpDual f₂, ⟨f₂, rfl⟩⟩ : S) =
            ⟨toLpDual (f₁ + f₂), ⟨f₁ + f₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hadd, hφ₀_apply (f₁ + f₂), hφ₀_apply f₁, hφ₀_apply f₂]
        simp
      map_smul' := by
        rintro c ⟨u, f, rfl⟩
        have hsmul : c • (⟨toLpDual f, ⟨f, rfl⟩⟩ : S) =
            ⟨toLpDual (c • f), ⟨c • f, rfl⟩⟩ := by
          ext; simp [map_smul]
        rw [hsmul, hφ₀_apply (c • f), hφ₀_apply f]
        simp [smul_eq_mul] }
  let φ₀ : S →L[ℝ] ℝ := φ₀Lin.mkContinuous (Real.sqrt C) (by
    rintro ⟨u, f, rfl⟩
    change |φ₀Fun ⟨toLpDual f, ⟨f, rfl⟩⟩| ≤ Real.sqrt C * ‖(⟨toLpDual f, ⟨f, rfl⟩⟩ : S)‖
    rw [hφ₀_apply f]
    have hsq : (f h) ^ 2 ≤ (Real.sqrt C * ‖toLpDual f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nonneg, hnorm_sq f]
      exact hC f
    have h_abs : |f h| ≤ |Real.sqrt C * ‖toLpDual f‖| := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))] using h_abs)
  let eSK : S →L[ℝ] K :=
    { toFun := fun u => ⟨u.1, S.le_topologicalClosure u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := Continuous.subtype_mk continuous_subtype_val _ }
  have heSK_dense : DenseRange eSK := by
    rw [denseRange_iff_closure_range]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    change y ∈ (S.topologicalClosure : Set (Lp ℝ 2 ν)) at hy
    rw [Submodule.topologicalClosure_coe] at hy
    rw [Metric.mem_closure_iff] at hy ⊢
    intro ε hε
    obtain ⟨s, hsS, hdist⟩ := hy ε hε
    refine ⟨eSK ⟨s, hsS⟩, ⟨⟨s, hsS⟩, rfl⟩, ?_⟩
    simpa [eSK, Subtype.dist_eq] using hdist
  have heSK_unif : IsUniformInducing eSK :=
    Isometry.isUniformInducing fun _ _ => rfl
  let φ : K →L[ℝ] ℝ := φ₀.extend eSK
  have hφ_eq : ∀ f : StrongDual ℝ W,
      φ ⟨toLpDual f, S.le_topologicalClosure ⟨f, rfl⟩⟩ = f h := by
    intro f
    have heq := ContinuousLinearMap.extend_eq φ₀ heSK_dense heSK_unif ⟨toLpDual f, ⟨f, rfl⟩⟩
    simpa [eSK, φ, φ₀, φ₀Lin, hφ₀_apply] using heq
  let ξK : K := (InnerProductSpace.toDual ℝ K).symm φ
  let ξ : Lp ℝ 2 ν := ξK.1
  have hξ_mem : ξ ∈ (K : Set (Lp ℝ 2 ν)) := ξK.2
  have hξ_ae_m : AEStronglyMeasurable (ξ : W → ℝ) ν := Lp.aestronglyMeasurable ξ
  have hξ_memLp : MemLp (ξ : W → ℝ) 2 ν := Lp.memLp ξ
  have hξ_inner : ∀ f : StrongDual ℝ W, ∫ x, ξ x * f x ∂ν = f h := by
    intro f
    let uK : K := ⟨toLpDual f, S.le_topologicalClosure ⟨f, rfl⟩⟩
    have h1 : ⟪ξK, uK⟫ = φ uK := by
      simp [ξK]
    rw [hφ_eq f] at h1
    have h2 : ⟪ξ, toLpDual f⟫ = ⟪ξK, uK⟫ := rfl
    rw [← h2, MeasureTheory.L2.inner_def] at h1
    have h_congr : ∀ᵐ x ∂ν, ⟪ξ x, (toLpDual f) x⟫ = ξ x * f x := by
      filter_upwards [hcoe_eq f] with x hx
      rw [hx, real_inner_eq_re_inner]
      simp [RCLike.inner_apply, mul_comm]
    rw [← integral_congr_ae h_congr]
    exact h1
  have hex_seq : ∃ f_seq : ℕ → StrongDual ℝ W,
      Tendsto (fun n => toLpDual (f_seq n)) atTop (𝓝 ξ) := by
    have hcl : ξ ∈ closure (S : Set (Lp ℝ 2 ν)) := by
      change ξ ∈ (S.topologicalClosure : Set (Lp ℝ 2 ν)) at hξ_mem
      rw [Submodule.topologicalClosure_coe] at hξ_mem
      exact hξ_mem
    have hchoose : ∀ n : ℕ, ∃ f : StrongDual ℝ W,
        dist (toLpDual f) ξ < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨u, huS, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / (n + 1 : ℝ)) (by positivity)
      obtain ⟨f, rfl⟩ := huS
      exact ⟨f, by rw [dist_comm]; exact hdist⟩
    choose f_seq hf_seq using hchoose
    refine ⟨f_seq, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hf_seq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f_seq, hf_tend⟩ := hex_seq
  have h_inMeas : TendstoInMeasure ν (fun n x => (f_seq n) x) atTop (ξ : W → ℝ) := by
    have h_inMeas0 : TendstoInMeasure ν (fun n => ((toLpDual (f_seq n) : Lp ℝ 2 ν) : W → ℝ))
        atTop (ξ : W → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp hf_tend
    refine fun ε hε => (h_inMeas0 ε hε).congr fun n => measure_congr ?_
    filter_upwards [hcoe_eq (f_seq n)] with x hx
    change (ε ≤ edist ((toLpDual (f_seq n) : Lp ℝ 2 ν) x) (ξ x)) =
      (ε ≤ edist ((f_seq n) x) (ξ x))
    rw [hx]
  obtain ⟨φ_sub, hφ_mono, hφ_ae⟩ := h_inMeas.exists_seq_tendsto_ae
  let g : ℕ → StrongDual ℝ W := fun k => f_seq (φ_sub k)
  have hg_tend_Lp : Tendsto (fun k => toLpDual (g k)) atTop (𝓝 ξ) :=
    hf_tend.comp hφ_mono.tendsto_atTop
  have hg_sq_tend : Tendsto (fun k => ∫ x, (g k x) ^ 2 ∂ν) atTop (𝓝 (‖ξ‖ ^ 2)) := by
    have hnorm : Tendsto (fun k => ‖toLpDual (g k)‖ ^ 2) atTop (𝓝 (‖ξ‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hg_tend_Lp
    simpa [hnorm_sq] using hnorm
  have hg_diff_tend : Tendsto (fun k => ∫ x, (g k x - ξ x) ^ 2 ∂ν) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k => ‖toLpDual (g k) - ξ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hg_tend_Lp.sub_const ξ).norm.pow 2
    refine hnorm0.congr fun k => ?_
    have h_ae : ((toLpDual (g k) - ξ : Lp ℝ 2 ν) : W → ℝ) =ᵐ[ν] fun x => g k x - ξ x := by
      filter_upwards [hcoe_eq (g k), Lp.coeFn_sub (toLpDual (g k)) ξ] with x hx1 hx2
      rw [hx2, Pi.sub_apply, hx1]
    rw [← real_inner_self_eq_norm_sq (toLpDual (g k) - ξ), MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hξ_exp2_int : Integrable (fun x => Real.exp (2 * ξ x)) ν := by
    have h_bound : ∀ k, ∫⁻ x, ENNReal.ofReal (Real.exp (2 * g k x)) ∂ν =
        ENNReal.ofReal (Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν)) := by
      intro k
      have hint_g : Integrable (fun x => Real.exp (2 * g k x)) ν :=
        integrable_exp_mul_dual ν (g k) 2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      rw [mgf_dual_eq ν hmean (g k) 2]
      ring_nf
    have h_lim_eq : Tendsto (fun k => ENNReal.ofReal (Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (2 * ‖ξ‖ ^ 2)))) := by
      have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (2 * r))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact (hc.continuousAt.tendsto).comp hg_sq_tend
    have h_liminf_le : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * ξ x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (2 * ‖ξ‖ ^ 2)) := by
      have h_ae_lim : ∀ᵐ x ∂ν, Tendsto (fun k => ENNReal.ofReal (Real.exp (2 * g k x)))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (2 * ξ x)))) := by
        filter_upwards [hφ_ae] with x hx
        have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (2 * r))) :=
          ENNReal.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        exact (hc.continuousAt.tendsto).comp hx
      have h_fatou := lintegral_liminf_le (μ := ν) (u := atTop)
        (f := fun k x => ENNReal.ofReal (Real.exp (2 * g k x)))
        (fun k => Measurable.ennreal_ofReal
          (Real.continuous_exp.measurable.comp (measurable_const.mul (g k).continuous.measurable)))
      have h_ae_eq : (fun x => ENNReal.ofReal (Real.exp (2 * ξ x))) =ᵐ[ν]
          (fun x => liminf (fun k => ENNReal.ofReal (Real.exp (2 * g k x))) atTop) := by
        filter_upwards [h_ae_lim] with x hx
        exact hx.liminf_eq.symm
      rw [lintegral_congr_ae h_ae_eq]
      refine h_fatou.trans ?_
      simp_rw [h_bound]
      exact h_lim_eq.liminf_eq.le
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hξ_ae_m, ?_⟩
    have h_has : HasFiniteIntegral (fun x => Real.exp (2 * ξ x)) ν := by
      rw [HasFiniteIntegral]
      have h_eq_nn : (fun x => (‖Real.exp (2 * ξ x)‖ₑ : ℝ≥0∞)) =
          fun x => ENNReal.ofReal (Real.exp (2 * ξ x)) := by
        ext x
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      rw [h_eq_nn]
      exact lt_of_le_of_lt h_liminf_le ENNReal.ofReal_lt_top
    exact h_has
  have hξ_exp_int : Integrable (fun x => Real.exp (ξ x)) ν := by
    refine ((integrable_const (1 : ℝ)).add hξ_exp2_int).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hξ_ae_m) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsq : Real.exp (ξ x) ≤ 1 + Real.exp (2 * ξ x) := by
      by_cases h0 : ξ x ≤ 0
      · have hle1 : Real.exp (ξ x) ≤ 1 := Real.exp_le_one_iff.mpr h0
        linarith [Real.exp_pos (2 * ξ x)]
      · have hge0 : 0 < ξ x := lt_of_not_ge h0
        have hle2 : Real.exp (ξ x) ≤ Real.exp (2 * ξ x) := Real.exp_le_exp.mpr (by linarith)
        linarith
    exact hsq
  have hξ_char : ∀ L : StrongDual ℝ W,
      ∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν =
        cexp (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((L h : ℝ) : ℂ) - ((Var[L; ν] : ℝ) : ℂ) / 2) := by
    intro L
    have hg_L_tend : Tendsto (fun k => ∫ x, g k x * L x ∂ν) atTop (𝓝 (L h)) := by
      have h_inn : Tendsto (fun k => ⟪toLpDual (g k), toLpDual L⟫) atTop
          (𝓝 ⟪ξ, toLpDual L⟫) :=
        (hg_tend_Lp.inner tendsto_const_nhds)
      have h_eq_k : ∀ k, ⟪toLpDual (g k), toLpDual L⟫ = ∫ x, g k x * L x ∂ν := by
        intro k
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hcoe_eq (g k), hcoe_eq L] with x hx1 hx2
        simp [hx1, hx2, mul_comm]
      have h_eq_lim : ⟪ξ, toLpDual L⟫ = L h := by
        rw [MeasureTheory.L2.inner_def]
        have h_congr : ∀ᵐ x ∂ν, ⟪ξ x, (toLpDual L) x⟫ = ξ x * L x := by
          filter_upwards [hcoe_eq L] with x hx2
          simp [hx2, mul_comm]
        rw [integral_congr_ae h_congr, hξ_inner L]
      simpa [h_eq_k, h_eq_lim] using h_inn
    have h_rhs_tend : Tendsto (fun k => ∫ x, cexp ((g k x : ℂ) + I * (L x : ℂ)) ∂ν) atTop
        (𝓝 (cexp (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((L h : ℝ) : ℂ) -
          ((Var[L; ν] : ℝ) : ℂ) / 2))) := by
      simp_rw [integral_cexp_dual_add_I_dual ν hmean _ L,
        ← variance_dual_eq_integral_sq ν hmean L]
      have ht1 : Tendsto (fun k => ((∫ x, (g k x) ^ 2 ∂ν : ℝ) : ℂ) / 2) atTop
          (𝓝 (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hg_sq_tend).div_const 2
      have ht2 : Tendsto (fun k => I * ((∫ x, g k x * L x ∂ν : ℝ) : ℂ)) atTop
          (𝓝 (I * ((L h : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hg_L_tend).const_mul I
      exact ((ht1.add ht2).sub_const (((Var[L; ν] : ℝ) : ℂ) / 2)).cexp
    have h_lhs_tend : Tendsto (fun k => ∫ x, cexp ((g k x : ℂ) + I * (L x : ℂ)) ∂ν) atTop
        (𝓝 (∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν)) := by
      have hint_ξL : Integrable (fun x => cexp ((ξ x : ℂ) + I * (L x : ℂ))) ν := by
        refine hξ_exp_int.mono' ?_ ?_
        · exact (Complex.continuous_exp.comp_aestronglyMeasurable
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hξ_ae_m).add
              (Continuous.aestronglyMeasurable (by fun_prop))))
        · filter_upwards with x
          rw [Complex.norm_exp]
          simp
      have hint_gL : ∀ k, Integrable (fun x => cexp ((g k x : ℂ) + I * (L x : ℂ))) ν := by
        intro k
        refine (integrable_exp_mul_dual ν (g k) 1).mono' (by fun_prop) ?_
        filter_upwards with x
        rw [Complex.norm_exp]
        simp
      have hsq_sum_int : ∀ k, Integrable (fun x => (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ν := by
        intro k
        have h1 : Integrable (fun x => Real.exp (2 * g k x)) ν :=
          integrable_exp_mul_dual ν (g k) 2
        refine ((h1.const_mul 2).add (hξ_exp2_int.const_mul 2)).mono' ?_ ?_
        · exact (((Real.continuous_exp.comp (g k).continuous).aestronglyMeasurable.add
            (Real.continuous_exp.comp_aestronglyMeasurable hξ_ae_m)).pow 2)
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have ha : (Real.exp (g k x)) ^ 2 = Real.exp (2 * g k x) := by
            rw [← Real.exp_nat_mul]; ring_nf
          have hb : (Real.exp (ξ x)) ^ 2 = Real.exp (2 * ξ x) := by
            rw [← Real.exp_nat_mul]; ring_nf
          have hsq_nonneg := sq_nonneg (Real.exp (g k x) - Real.exp (ξ x))
          rw [sub_sq, ha, hb] at hsq_nonneg
          rw [add_sq, ha, hb]
          dsimp only [Pi.add_apply]
          linarith
      obtain ⟨K_bnd, hK_pos, hK_bnd⟩ : ∃ K_bnd : ℝ, 0 < K_bnd ∧
          ∀ᶠ k in atTop, ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤ K_bnd := by
        have h_bnd_int : ∀ k, ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤
            2 * Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
          intro k
          have h1 : Integrable (fun x => Real.exp (2 * g k x)) ν :=
            integrable_exp_mul_dual ν (g k) 2
          have h_le : ∀ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ≤
              2 * Real.exp (2 * g k x) + 2 * Real.exp (2 * ξ x) := by
            intro x
            have ha : (Real.exp (g k x)) ^ 2 = Real.exp (2 * g k x) := by
              rw [← Real.exp_nat_mul]; ring_nf
            have hb : (Real.exp (ξ x)) ^ 2 = Real.exp (2 * ξ x) := by
              rw [← Real.exp_nat_mul]; ring_nf
            nlinarith [sq_nonneg (Real.exp (g k x) - Real.exp (ξ x)), ha, hb]
          calc ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν
              ≤ ∫ x, (2 * Real.exp (2 * g k x) + 2 * Real.exp (2 * ξ x)) ∂ν :=
                integral_mono (hsq_sum_int k) ((h1.const_mul 2).add (hξ_exp2_int.const_mul 2)) h_le
            _ = 2 * ∫ x, Real.exp (2 * g k x) ∂ν + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
                rw [integral_add (h1.const_mul 2) (hξ_exp2_int.const_mul 2),
                  integral_const_mul, integral_const_mul]
            _ = 2 * Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
                rw [mgf_dual_eq ν hmean (g k) 2]
                ring_nf
        have hev : ∀ᶠ k in atTop, ∫ x, (g k x) ^ 2 ∂ν ≤ ‖ξ‖ ^ 2 + 1 :=
          hg_sq_tend (Iic_mem_nhds (by linarith))
        refine ⟨2 * Real.exp (2 * (‖ξ‖ ^ 2 + 1)) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν + 1,
          by positivity, ?_⟩
        filter_upwards [hev] with k hk
        refine (h_bnd_int k).trans ?_
        have hexp_le : Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) ≤ Real.exp (2 * (‖ξ‖ ^ 2 + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let ε : ℝ := δ / (4 * K_bnd)
      have hε : 0 < ε := by positivity
      have hev_diff : ∀ᶠ k in atTop, ∫ x, (g k x - ξ x) ^ 2 ∂ν < ε * (δ / 4) :=
        hg_diff_tend (gt_mem_nhds (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_diff.and hK_bnd)
      refine ⟨N, fun k hk => ?_⟩
      obtain ⟨hdiff_lt, hK_le⟩ := hN k hk
      rw [dist_eq_norm, ← integral_sub (hint_gL k) hint_ξL]
      have h_pt : ∀ x, ‖cexp ((g k x : ℂ) + I * (L x : ℂ)) -
          cexp ((ξ x : ℂ) + I * (L x : ℂ))‖ ≤
          (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 := by
        intro x
        rw [Complex.exp_add, Complex.exp_add, ← sub_mul, norm_mul]
        have hI_norm : ‖cexp (I * (L x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [hI_norm, mul_one, ← ofReal_exp, ← ofReal_exp, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        refine (abs_exp_sub_exp_le (g k x) (ξ x)).trans ?_
        have hsq : 0 ≤ ((1 / Real.sqrt ε) * |g k x - ξ x| -
            Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) ^ 2 := sq_nonneg _
        have h_expand : ((1 / Real.sqrt ε) * |g k x - ξ x| -
            Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) ^ 2 =
            (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 -
            2 * (|g k x - ξ x| * (Real.exp (g k x) + Real.exp (ξ x))) := by
          have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          have h_ab : (1 / Real.sqrt ε) * Real.sqrt ε = 1 :=
            one_div_mul_cancel hsq_pos.ne'
          rw [sub_sq, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hε.le, sq_abs]
          calc (1 / ε) * (g k x - ξ x) ^ 2 -
                2 * ((1 / Real.sqrt ε) * |g k x - ξ x|) *
                  (Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) +
                ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2
              = (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 -
                  2 * ((1 / Real.sqrt ε) * Real.sqrt ε) *
                    (|g k x - ξ x| * (Real.exp (g k x) + Real.exp (ξ x))) := by ring
            _ = _ := by rw [h_ab, mul_one]
        linarith [mul_nonneg (abs_nonneg (g k x - ξ x))
          (add_pos (Real.exp_pos (g k x)) (Real.exp_pos (ξ x))).le]
      have hsq_diff_int : Integrable (fun x => (g k x - ξ x) ^ 2) ν :=
        ((hmemLp_id.continuousLinearMap_comp (g k)).sub hξ_memLp).integrable_sq
      have hint_rhs : Integrable (fun x =>
          (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ν :=
        (hsq_diff_int.const_mul _).add ((hsq_sum_int k).const_mul _)
      calc ‖∫ x, (cexp ((g k x : ℂ) + I * (L x : ℂ)) - cexp ((ξ x : ℂ) + I * (L x : ℂ))) ∂ν‖
          ≤ ∫ x, ‖cexp ((g k x : ℂ) + I * (L x : ℂ)) - cexp ((ξ x : ℂ) + I * (L x : ℂ))‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ((1 / ε) * (g k x - ξ x) ^ 2 +
              ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ∂ν :=
            integral_mono ((hint_gL k).sub hint_ξL).norm hint_rhs h_pt
        _ = (1 / ε) * ∫ x, (g k x - ξ x) ^ 2 ∂ν +
              ε * ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν := by
            rw [integral_add (hsq_diff_int.const_mul _) ((hsq_sum_int k).const_mul _),
              integral_const_mul, integral_const_mul]
        _ < (1 / ε) * (ε * (δ / 4)) + ε * K_bnd := by
            have h1_lt : (1 / ε) * ∫ x, (g k x - ξ x) ^ 2 ∂ν < (1 / ε) * (ε * (δ / 4)) :=
              mul_lt_mul_of_pos_left hdiff_lt (by positivity)
            have h2_le : ε * ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤ ε * K_bnd :=
              mul_le_mul_of_nonneg_left hK_le hε.le
            linarith
        _ = δ / 4 + δ / 4 := by
            have hεK : ε * K_bnd = δ / 4 := by
              dsimp [ε]
              have hne : K_bnd ≠ 0 := hK_pos.ne'
              field_simp [hne]
            have h1ε : (1 / ε) * (ε * (δ / 4)) = δ / 4 := by
              rw [← mul_assoc, one_div_mul_cancel hε.ne', one_mul]
            rw [hεK, h1ε]
        _ < δ := by linarith
    exact tendsto_nhds_unique h_lhs_tend h_rhs_tend
  let ρ : W → ℝ := fun x => Real.exp (ξ x - ‖ξ‖ ^ 2 / 2)
  have hρ_aem : AEMeasurable ρ ν :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
      hξ_ae_m).aemeasurable
  have hρ_int : Integrable ρ ν := by
    have h_eq : ρ = fun x => Real.exp (-(‖ξ‖ ^ 2 / 2)) * Real.exp (ξ x) := by
      ext x; dsimp only [ρ]; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq]
    exact hξ_exp_int.const_mul _
  have hρ_int_one : ∫ x, ρ x ∂ν = 1 := by
    have h0 := hξ_char 0
    simp only [zero_apply, ofReal_zero, mul_zero, add_zero] at h0
    have hvar0 : Var[(0 : StrongDual ℝ W); ν] = 0 := by simp
    rw [hvar0, ofReal_zero, zero_div, sub_zero] at h0
    have h_eq : (∫ x, (ρ x : ℂ) ∂ν) =
        (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * ∫ x, cexp (ξ x : ℂ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [ρ]
      rw [← ofReal_exp (ξ x), ← ofReal_mul, ← Real.exp_add]
      congr 1; ring_nf
    rw [h0] at h_eq
    have h_one : (∫ x, (ρ x : ℂ) ∂ν) = 1 := by
      rw [h_eq, ← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]
      simp
    have h_re : ((∫ x, ρ x ∂ν : ℝ) : ℂ) = (1 : ℂ) := by
      rw [← integral_complex_ofReal]
      exact h_one
    exact Complex.ofReal_injective h_re
  let ν' : Measure W := ν.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hν'_prob : IsProbabilityMeasure ν' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rw [hρ_int_one, ENNReal.ofReal_one]
  have hν_map_eq : ν.map (fun x => x + h) = ν' := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_map_add_const, IsGaussian.charFunDual_eq, integral_complex_ofReal,
      integral_dual_eq_zero ν hmean L, ofReal_zero, zero_mul, zero_sub]
    rw [charFunDual_apply, integral_withDensity_eq_integral_toReal_smul₀ hρ_aem.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h_int_eq : (∫ x, (ENNReal.ofReal (ρ x)).toReal • cexp ((L x : ℂ) * I) ∂ν) =
        (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * ∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos (ξ x - ‖ξ‖ ^ 2 / 2)).le, Complex.real_smul]
      rw [Complex.exp_add, ← ofReal_exp (ξ x), ← mul_assoc, ← ofReal_mul]
      have h_mul : ρ x = Real.exp (-(‖ξ‖ ^ 2 / 2)) * Real.exp (ξ x) := by
        dsimp only [ρ]; rw [← Real.exp_add]; congr 1; ring
      rw [← h_mul, mul_comm (L x : ℂ) I]
    rw [h_int_eq, hξ_char L, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine Set.mem_iInter₂.mpr fun L_sub ⟨hL_meas, hL_prob⟩ => ?_
  have h_compl0 : ν (L_sub : Set W)ᶜ = 0 := (prob_compl_eq_zero_iff hL_meas).mpr hL_prob
  have hν'_ac : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have h_compl0' : ν' (L_sub : Set W)ᶜ = 0 := hν'_ac h_compl0
  have hν'_prob_L : ν' (L_sub : Set W) = 1 := (prob_compl_eq_zero_iff hL_meas).mp h_compl0'
  have hmap_L : ν ((fun x => x + h) ⁻¹' (L_sub : Set W)) = 1 := by
    rw [← Measure.map_apply (continuous_add_const h).measurable hL_meas, hν_map_eq]
    exact hν'_prob_L
  have hinter : ν ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W))) = 1 := by
    have hcompl_pre : ν ((fun x => x + h) ⁻¹' (L_sub : Set W))ᶜ = 0 :=
      (prob_compl_eq_zero_iff (hL_meas.preimage (continuous_add_const h).measurable)).mpr
        hmap_L
    have hinter_compl : ν ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W)))ᶜ = 0 := by
      rw [Set.compl_inter]
      exact measure_union_null h_compl0 hcompl_pre
    exact (prob_compl_eq_zero_iff
      (hL_meas.inter (hL_meas.preimage (continuous_add_const h).measurable))).mp
      hinter_compl
  have hne : ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hinter
    exact zero_ne_one hinter
  obtain ⟨y, hyL, hyhL⟩ := hne
  have hsub : (y + h) - y ∈ L_sub := L_sub.sub_mem hyhL hyL
  simpa [add_sub_cancel_left] using hsub

theorem main_aux : type_of% @OMA.S_mo_140278.main := by
  intro W _ _ _ _ _ _ ν _ hmean
  exact Set.Subset.antisymm
    (subset_cameronMartin_of_fullMeasure_inter ν)
    (cameronMartin_subset_fullMeasure_inter ν hmean)

end OMA.P_mo_140278

theorem OMA.solution : type_of% @OMA.S_mo_140278.main :=
  OMA.P_mo_140278.main_aux
