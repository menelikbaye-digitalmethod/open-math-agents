import OMAStatements.S_mo_269402

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace P_mo_269402

private theorem deriv_nonneg_of_monotone {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_mono : Monotone f) (y : ℝ) :
    0 ≤ deriv f y := by
  have ht := (hf_diff y).hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_pos
  have ht0 : (0 : ℝ) < t := ht_pos
  have hdiff : 0 ≤ f (y + t) - f y := sub_nonneg.mpr (hf_mono (by linarith))
  exact mul_nonneg (inv_nonneg.mpr ht0.le) hdiff

private theorem deriv_measurable {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) :
    Measurable (deriv f) := by
  let g : ℕ → ℝ → ℝ := fun n y => ((n : ℝ) + 1) * (f (y + ((n : ℝ) + 1)⁻¹) - f y)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
    (Continuous.measurable (by
      refine continuous_const.mul ((hf_diff.continuous.comp (continuous_id.add continuous_const)).sub
        hf_diff.continuous)))
  refine measurable_of_tendsto_metrizable hg_meas ?_
  rw [tendsto_pi_nhds]
  intro y
  have ht := (hf_diff y).hasDerivAt.tendsto_slope_zero_right
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)
  have hcomp := ht.comp hinv
  simpa [g, Function.comp_def, smul_eq_mul, inv_inv] using hcomp

private theorem deriv_integrable_and_bound {f : ℝ → ℝ} {c : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_mono : Monotone f) (hf_bdd : ∀ x, |f x| ≤ c) :
    Integrable (deriv f) volume ∧ ∫ y : ℝ, deriv f y ≤ 2 * c := by
  have hc0 : 0 ≤ c := le_trans (abs_nonneg (f 0)) (hf_bdd 0)
  have hmeas := deriv_measurable hf_diff
  have hnonneg : ∀ y, 0 ≤ deriv f y := deriv_nonneg_of_monotone hf_diff hf_mono
  let g : ℕ → ℝ → ℝ := fun n y => ((n : ℝ) + 1) * (f (y + ((n : ℝ) + 1)⁻¹) - f y)
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n =>
    continuous_const.mul ((hf_diff.continuous.comp (continuous_id.add continuous_const)).sub
      hf_diff.continuous)
  have hg_nonneg : ∀ n y, 0 ≤ g n y := fun n y =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hf_mono (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])))
  have hg_tendsto : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (deriv f y)) := by
    intro y
    have ht := (hf_diff y).hasDerivAt.tendsto_slope_zero_right
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
    simpa [g, Function.comp_def, smul_eq_mul, inv_inv] using ht.comp hinv
  have hlim_set : ∀ R : ℕ, ∫⁻ y in Set.Ioc (-(R : ℝ)) (R : ℝ), ENNReal.ofReal (deriv f y) ≤
      ENNReal.ofReal (2 * c) := by
    intro R
    have hliminf : ∀ y, ENNReal.ofReal (deriv f y) =
        liminf (fun n => ENNReal.ofReal (g n y)) atTop := fun y =>
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg_tendsto y)).liminf_eq).symm
    simp_rw [hliminf]
    refine (lintegral_liminf_le fun n => (hg_cont n).measurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le ((Eventually.of_forall fun n => ?_).frequently)
    have hRle : -(R : ℝ) ≤ (R : ℝ) := by linarith
    have hint_g : IntegrableOn (g n) (Set.Ioc (-(R : ℝ)) (R : ℝ)) volume :=
      (hg_cont n).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun y => hg_nonneg n y)]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le hRle]
    let h : ℝ := ((n : ℝ) + 1)⁻¹
    have hh_pos : 0 < h := inv_pos.mpr (by positivity)
    have hnh : ((n : ℝ) + 1) * h = 1 := mul_inv_cancel₀ (ne_of_gt (by positivity))
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
      hf_diff.continuous.intervalIntegrable a b
    have hsplit1 : ∫ y in (-(R : ℝ))..(R + h), f y =
        (∫ y in (-(R : ℝ))..(R : ℝ), f y) + ∫ y in (R : ℝ)..(R + h), f y :=
      (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
    have hsplit2 : ∫ y in (-(R : ℝ))..(R + h), f y =
        (∫ y in (-(R : ℝ))..(-(R : ℝ) + h), f y) + ∫ y in (-(R : ℝ) + h)..(R + h), f y :=
      (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
    have hshift : ∫ y in (-(R : ℝ))..(R : ℝ), f (y + h) =
        ∫ y in (-(R : ℝ) + h)..(R + h), f y :=
      intervalIntegral.integral_comp_add_right f h
    have hg_eq : ∫ y in (-(R : ℝ))..(R : ℝ), g n y =
        ((n : ℝ) + 1) * ((∫ y in (R : ℝ)..(R + h), f y) -
          ∫ y in (-(R : ℝ))..(-(R : ℝ) + h), f y) := by
      have hsub : ∫ y in (-(R : ℝ))..(R : ℝ), (f (y + h) - f y) =
          (∫ y in (-(R : ℝ))..(R : ℝ), f (y + h)) - ∫ y in (-(R : ℝ))..(R : ℝ), f y :=
        intervalIntegral.integral_sub (hf_diff.continuous.comp (continuous_id.add continuous_const) |>.intervalIntegrable _ _) (hf_int _ _)
      change ∫ y in (-(R : ℝ))..(R : ℝ), ((n : ℝ) + 1) * (f (y + h) - f y) = _
      rw [intervalIntegral.integral_const_mul, hsub, hshift]
      congr 1
      linarith [hsplit1, hsplit2]
    have hb1 : ∫ y in (R : ℝ)..(R + h), f y ≤ h * c := by
      have hle : ∫ y in (R : ℝ)..(R + h), f y ≤ ∫ _y in (R : ℝ)..(R + h), c :=
        intervalIntegral.integral_mono_on (by linarith) (hf_int _ _) intervalIntegrable_const
          fun y _ => (abs_le.mp (hf_bdd y)).2
      simpa using hle.trans_eq (by simp [smul_eq_mul, add_sub_cancel_left])
    have hb2 : -(h * c) ≤ ∫ y in (-(R : ℝ))..(-(R : ℝ) + h), f y := by
      have hle : ∫ _y in (-(R : ℝ))..(-(R : ℝ) + h), (-c) ≤
          ∫ y in (-(R : ℝ))..(-(R : ℝ) + h), f y :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hf_int _ _)
          fun y _ => (abs_le.mp (hf_bdd y)).1
      simpa [smul_eq_mul, add_sub_cancel_left] using hle
    rw [hg_eq]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  have hlint_all : ∫⁻ y : ℝ, ENNReal.ofReal (deriv f y) ≤ ENNReal.ofReal (2 * c) := by
    let F : ℕ → ℝ → ENNReal := fun R =>
      (Set.Ioc (-(R : ℝ)) (R : ℝ)).indicator (fun y => ENNReal.ofReal (deriv f y))
    have hF_meas : ∀ R : ℕ, Measurable (F R) := fun R =>
      (hmeas.ennreal_ofReal).indicator measurableSet_Ioc
    have hF_mono : Monotone F := by
      intro m n hmn y
      dsimp only [F]
      by_cases hy : y ∈ Set.Ioc (-(m : ℝ)) (m : ℝ)
      · have hy' : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
          have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          exact ⟨by linarith [hy.1], hy.2.trans hm_le⟩
        simp [hy, hy']
      · simp [hy]
    have hF_tend : ∀ y, Tendsto (fun R : ℕ => F R y) atTop (𝓝 (ENNReal.ofReal (deriv f y))) := by
      intro y
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y| + 1) fun R hR => ?_
      have h1 : |y| < (R : ℝ) := by
        have hceil : |y| ≤ Nat.ceil |y| := Nat.le_ceil _
        have hR' : (Nat.ceil |y| + 1 : ℝ) ≤ R := by exact_mod_cast hR
        linarith
      have hy : y ∈ Set.Ioc (-(R : ℝ)) (R : ℝ) := by
        have habs := abs_lt.mp h1
        exact ⟨habs.1, habs.2.le⟩
      simp [F, hy]
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
      (fun R => (hF_meas R).aemeasurable)
      (ae_of_all volume fun y m n hmn => hF_mono hmn y) (ae_of_all volume hF_tend)
    refine le_of_tendsto hmct (Eventually.of_forall fun R => ?_)
    have hR_eq : ∫⁻ y, F R y = ∫⁻ y in Set.Ioc (-(R : ℝ)) (R : ℝ), ENNReal.ofReal (deriv f y) :=
      lintegral_indicator measurableSet_Ioc _
    exact hR_eq ▸ hlim_set R
  have hint : Integrable (deriv f) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hnorm : (fun y : ℝ => (‖deriv f y‖ₑ : ENNReal)) = fun y => ENNReal.ofReal (deriv f y) := by
      ext y
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnonneg y)]
    rw [HasFiniteIntegral, hnorm]
    exact hlint_all.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
  exact hlint_all

private theorem gaussianPDFReal_le_one (y : ℝ) : gaussianPDFReal 0 1 y ≤ 1 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : 1 ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  exact mul_le_one₀ hinv (by positivity) hexp

private theorem abs_mul_gaussianPDFReal_le_one (y : ℝ) : |y| * gaussianPDFReal 0 1 y ≤ 1 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : 1 ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hy_le : |y| ≤ y ^ 2 / 2 + 1 := by
    have : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs y]
  have hexp_ge : |y| ≤ Real.exp (y ^ 2 / 2) := hy_le.trans (Real.add_one_le_exp (y ^ 2 / 2))
  have hmul : |y| * Real.exp (-y ^ 2 / 2) ≤ 1 := by
    have hpos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
    rw [show (-y ^ 2 / 2 : ℝ) = -(y ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hexp_ge
  calc
    |y| * ((√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
        = (√(2 * Real.pi))⁻¹ * (|y| * Real.exp (-y ^ 2 / 2)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hinv hmul (by positivity) (by norm_num)
    _ = 1 := one_mul 1

private theorem expectation_deriv_bounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (hY : HasGaussianLaw Y P) (hEY : P[Y] = 0) (hVY : Var[Y; P] = 1)
    {f : ℝ → ℝ} {c : ℝ} (hf_diff : Differentiable ℝ f) (hf_mono : Monotone f)
    (hf_bdd : ∀ x, |f x| ≤ c) :
    Integrable (fun ω => deriv f (Y ω)) P ∧ P[fun ω => deriv f (Y ω)] ≤ 2 * c ∧
    Integrable (fun ω => |Y ω| * deriv f (Y ω)) P ∧
    P[fun ω => |Y ω| * deriv f (Y ω)] ≤ 2 * c := by
  have hmap : P.map Y = gaussianReal 0 1 := by
    rw [hY.map_eq_gaussianReal, hEY, hVY, Real.toNNReal_one]
  obtain ⟨hint_df, hbd_df⟩ := deriv_integrable_and_bound hf_diff hf_mono hf_bdd
  have hmeas_df := deriv_measurable hf_diff
  have hnonneg_df := deriv_nonneg_of_monotone hf_diff hf_mono
  have hint_g1 : Integrable (fun y => gaussianPDFReal 0 1 y * deriv f y) volume := by
    refine hint_df.mono' ( (by fun_prop : Measurable (gaussianPDFReal 0 1)).mul hmeas_df |>.aestronglyMeasurable ) ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hnonneg_df y))]
    calc
      gaussianPDFReal 0 1 y * deriv f y ≤ 1 * deriv f y :=
        mul_le_mul_of_nonneg_right (gaussianPDFReal_le_one y) (hnonneg_df y)
      _ = deriv f y := one_mul _
  have hint_g2 : Integrable (fun y => gaussianPDFReal 0 1 y * (|y| * deriv f y)) volume := by
    refine hint_df.mono' ((by fun_prop : Measurable (gaussianPDFReal 0 1)).mul
      (continuous_abs.measurable.mul hmeas_df) |>.aestronglyMeasurable) ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (mul_nonneg (abs_nonneg y) (hnonneg_df y)))]
    calc
      gaussianPDFReal 0 1 y * (|y| * deriv f y)
          = (|y| * gaussianPDFReal 0 1 y) * deriv f y := by ring
      _ ≤ 1 * deriv f y := mul_le_mul_of_nonneg_right (abs_mul_gaussianPDFReal_le_one y) (hnonneg_df y)
      _ = deriv f y := one_mul _
  have hint_law1 : Integrable (deriv f) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, mul_comm] using hint_g1
  have hint_law2 : Integrable (fun y => |y| * deriv f y) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, mul_comm] using hint_g2
  have hP1 : Integrable (fun ω => deriv f (Y ω)) P :=
    (hmap ▸ hint_law1).comp_aemeasurable hY.aemeasurable
  have hP2 : Integrable (fun ω => |Y ω| * deriv f (Y ω)) P :=
    (hmap ▸ hint_law2).comp_aemeasurable hY.aemeasurable
  refine ⟨hP1, ?_, hP2, ?_⟩
  · have heq : P[fun ω => deriv f (Y ω)] = ∫ y : ℝ, gaussianPDFReal 0 1 y * deriv f y := by
      rw [← integral_map hY.aemeasurable hmeas_df.aestronglyMeasurable, hmap,
        integral_gaussianReal_eq_integral_smul (by norm_num)]
      simp [smul_eq_mul]
    rw [heq]
    refine (integral_mono hint_g1 hint_df fun y => ?_).trans hbd_df
    exact (mul_le_mul_of_nonneg_right (gaussianPDFReal_le_one y) (hnonneg_df y)).trans_eq (one_mul _)
  · have heq : P[fun ω => |Y ω| * deriv f (Y ω)] =
        ∫ y : ℝ, gaussianPDFReal 0 1 y * (|y| * deriv f y) := by
      have hint_map := integral_map (f := fun y : ℝ => |y| * deriv f y) hY.aemeasurable
        ((continuous_abs.measurable.mul hmeas_df).aestronglyMeasurable)
      change ∫ x, (fun y => |y| * deriv f y) (Y x) ∂P = _
      rw [← hint_map, hmap, integral_gaussianReal_eq_integral_smul (by norm_num)]
      simp [smul_eq_mul]
    rw [heq]
    refine (integral_mono hint_g2 hint_df fun y => ?_).trans hbd_df
    calc
      gaussianPDFReal 0 1 y * (|y| * deriv f y)
          = (|y| * gaussianPDFReal 0 1 y) * deriv f y := by ring
      _ ≤ 1 * deriv f y := mul_le_mul_of_nonneg_right (abs_mul_gaussianPDFReal_le_one y) (hnonneg_df y)
      _ = deriv f y := one_mul _

private theorem main_bound_of_lt_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Z : Ω → ℝ) (hXYZ : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P)
    (hEX : P[X] = 0) (hEY : P[Y] = 0) (hEZ : P[Z] = 0)
    (hVX : Var[X; P] = 1) (hVY : Var[Y; P] = 1) (_hVZ : Var[Z; P] = 1)
    (hρ_lt : |cov[X, Y; P]| < 1)
    {f : ℝ → ℝ} {c : ℝ} (hf_diff : Differentiable ℝ f) (hf_mono : Monotone f)
    (hf_bdd : ∀ x, |f x| ≤ c) :
    |P[fun ω => f (X ω) * deriv f (Y ω) * Z ω]| ≤
      ((4 * |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]| +
        2 * |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]|) /
        (1 - cov[X, Y; P] ^ 2)) * c ^ 2 := by
  have : IsProbabilityMeasure P := hXYZ.isProbabilityMeasure
  let ρ_XY := cov[X, Y; P]
  let ρ_YZ := cov[Y, Z; P]
  let ρ_XZ := cov[X, Z; P]
  have hden_pos : 0 < 1 - ρ_XY ^ 2 := by nlinarith [abs_lt.mp hρ_lt]
  have hden_ne : 1 - ρ_XY ^ 2 ≠ 0 := hden_pos.ne'
  have hX_g : HasGaussianLaw X P :=
    hXYZ.map_of_measurable (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (by fun_prop)
  have hY_g : HasGaussianLaw Y P :=
    hXYZ.map_of_measurable ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (by fun_prop)
  have hZ_g : HasGaussianLaw Z P :=
    hXYZ.map_of_measurable ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (by fun_prop)
  have hX_m2 : MemLp X 2 P := hX_g.memLp_two
  have hY_m2 : MemLp Y 2 P := hY_g.memLp_two
  have hZ_m2 : MemLp Z 2 P := hZ_g.memLp_two
  have hc0 : 0 ≤ c := le_trans (abs_nonneg (f 0)) (hf_bdd 0)
  have hmeas_df := deriv_measurable hf_diff
  have hnonneg_df := deriv_nonneg_of_monotone hf_diff hf_mono
  obtain ⟨hP_df, hbd_df, hP_Ydf, hbd_Ydf⟩ :=
    expectation_deriv_bounds P Y hY_g hEY hVY hf_diff hf_mono hf_bdd
  -- Step 1: Decompose X = ρ_XY * Y + U with U ⟂ Y
  let U : Ω → ℝ := fun ω => X ω - ρ_XY * Y ω
  let L_UY : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    { toLinearMap :=
        { toFun := fun p => (p.1 - ρ_XY * p.2.1, p.2.1)
          map_add' := fun p q => by ext <;> (simp; try ring)
          map_smul' := fun r p => by ext <;> (simp; try ring) }
      cont := by fun_prop }
  have hUY_g : HasGaussianLaw (fun ω => (U ω, Y ω)) P :=
    hXYZ.map_of_measurable L_UY L_UY.continuous.measurable
  have hU_g : HasGaussianLaw U P :=
    hUY_g.map_of_measurable (ContinuousLinearMap.fst ℝ ℝ ℝ) (by fun_prop)
  have hcov_UY : cov[U, Y; P] = 0 := by
    change cov[X - fun ω => ρ_XY * Y ω, Y; P] = 0
    rw [covariance_sub_left hX_m2 (hY_m2.const_mul ρ_XY) hY_m2,
      covariance_const_mul_left, covariance_self hY_g.aemeasurable, hVY]
    ring
  have hU_indep_Y : U ⟂ᵢ[P] Y := hUY_g.indepFun_of_covariance_eq_zero hcov_UY
  have hEU : P[U] = 0 := by
    change P[fun ω => X ω - ρ_XY * Y ω] = 0
    rw [integral_sub hX_g.integrable (hY_g.integrable.const_mul ρ_XY),
      integral_const_mul, hEX, hEY]
    ring
  have hVU : Var[U; P] = 1 - ρ_XY ^ 2 := by
    rw [← covariance_self hU_g.aemeasurable]
    change cov[X - fun ω => ρ_XY * Y ω, X - fun ω => ρ_XY * Y ω; P] = 1 - ρ_XY ^ 2
    rw [covariance_sub_left hX_m2 (hY_m2.const_mul ρ_XY) (hX_m2.sub (hY_m2.const_mul ρ_XY)),
      covariance_sub_right hX_m2 hX_m2 (hY_m2.const_mul ρ_XY),
      covariance_sub_right (hY_m2.const_mul ρ_XY) hX_m2 (hY_m2.const_mul ρ_XY),
      covariance_self hX_g.aemeasurable, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right,
      covariance_self hY_g.aemeasurable, covariance_comm Y X, hVX, hVY]
    ring
  have hE_absU : P[fun ω => |U ω|] ≤ 1 := by
    have hU2_int : Integrable (fun ω => U ω ^ 2) P := hU_g.memLp_two.integrable_sq
    have hU_abs_int : Integrable (fun ω => |U ω|) P := hU_g.integrable.abs
    have hEU2 : P[fun ω => U ω ^ 2] = 1 - ρ_XY ^ 2 := by
      have hv := variance_eq_integral hU_g.aemeasurable
      rw [hVU, hEU] at hv
      simpa using hv.symm
    let E := P[fun ω => |U ω|]
    have hsq_nonneg : 0 ≤ P[fun ω => (|U ω| - E) ^ 2] :=
      integral_nonneg fun ω => sq_nonneg _
    have hexpand : P[fun ω => (|U ω| - E) ^ 2] = P[fun ω => U ω ^ 2] - E ^ 2 := by
      have h1 : P[fun ω => (|U ω| - E) ^ 2] =
          ∫ ω, ((U ω ^ 2 - 2 * E * |U ω|) + E ^ 2) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [sub_sq, sq_abs]; ring
      have hint_add : ∫ ω, ((U ω ^ 2 - 2 * E * |U ω|) + E ^ 2) ∂P =
          (∫ ω, (U ω ^ 2 - 2 * E * |U ω|) ∂P) + ∫ _ω : Ω, E ^ 2 ∂P :=
        integral_add (hU2_int.sub (hU_abs_int.const_mul (2 * E))) (integrable_const (E ^ 2))
      have hint_sub : ∫ ω, (U ω ^ 2 - 2 * E * |U ω|) ∂P =
          P[fun ω => U ω ^ 2] - P[fun ω => (2 * E) * |U ω|] :=
        integral_sub hU2_int (hU_abs_int.const_mul (2 * E))
      rw [h1, hint_add, hint_sub, integral_const_mul, integral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      change P[fun ω => U ω ^ 2] - 2 * E * E + E ^ 2 = P[fun ω => U ω ^ 2] - E ^ 2
      ring
    rw [hexpand, hEU2] at hsq_nonneg
    nlinarith [sq_nonneg ρ_XY]
  have habsU_indep_df : (fun ω => |U ω|) ⟂ᵢ[P] (fun ω => deriv f (Y ω)) :=
    hU_indep_Y.comp continuous_abs.measurable hmeas_df
  have hU_df_int : Integrable (fun ω => |U ω| * deriv f (Y ω)) P :=
    habsU_indep_df.integrable_mul hU_g.integrable.abs hP_df
  have hU_df_eq : P[fun ω => |U ω| * deriv f (Y ω)] =
      P[fun ω => |U ω|] * P[fun ω => deriv f (Y ω)] :=
    habsU_indep_df.integral_mul_eq_mul_integral hU_g.integrable.abs.aestronglyMeasurable
      hP_df.aestronglyMeasurable
  have hX_df_int : Integrable (fun ω => |X ω| * deriv f (Y ω)) P := by
    have hdom : Integrable (fun ω => |Y ω| * deriv f (Y ω) + |U ω| * deriv f (Y ω)) P :=
      hP_Ydf.add hU_df_int
    refine hdom.mono' (((hX_g.aemeasurable.abs).mul (hmeas_df.comp_aemeasurable hY_g.aemeasurable)).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hnonneg_df _))]
    have htri : |X ω| ≤ |Y ω| + |U ω| := by
      have h1 : X ω = ρ_XY * Y ω + U ω := by dsimp [U]; ring
      calc
        |X ω| = |ρ_XY * Y ω + U ω| := by rw [h1]
        _ ≤ |ρ_XY * Y ω| + |U ω| := abs_add_le _ _
        _ = |ρ_XY| * |Y ω| + |U ω| := by rw [abs_mul]
        _ ≤ 1 * |Y ω| + |U ω| := by have := hρ_lt.le; gcongr
        _ = |Y ω| + |U ω| := by rw [one_mul]
    calc
      |X ω| * deriv f (Y ω) ≤ (|Y ω| + |U ω|) * deriv f (Y ω) :=
        mul_le_mul_of_nonneg_right htri (hnonneg_df _)
      _ = |Y ω| * deriv f (Y ω) + |U ω| * deriv f (Y ω) := by ring
  have hbd_Xdf : P[fun ω => |X ω| * deriv f (Y ω)] ≤ 4 * c := by
    have hle : P[fun ω => |X ω| * deriv f (Y ω)] ≤
        P[fun ω => |Y ω| * deriv f (Y ω) + |U ω| * deriv f (Y ω)] := by
      refine integral_mono hX_df_int (hP_Ydf.add hU_df_int) fun ω => ?_
      have htri : |X ω| ≤ |Y ω| + |U ω| := by
        have h1 : X ω = ρ_XY * Y ω + U ω := by dsimp [U]; ring
        calc
          |X ω| = |ρ_XY * Y ω + U ω| := by rw [h1]
          _ ≤ |ρ_XY * Y ω| + |U ω| := abs_add_le _ _
          _ = |ρ_XY| * |Y ω| + |U ω| := by rw [abs_mul]
          _ ≤ 1 * |Y ω| + |U ω| := by have := hρ_lt.le; gcongr
          _ = |Y ω| + |U ω| := by rw [one_mul]
      nlinarith [hnonneg_df (Y ω)]
    rw [integral_add hP_Ydf hU_df_int, hU_df_eq] at hle
    have hprod : P[fun ω => |U ω|] * P[fun ω => deriv f (Y ω)] ≤ 1 * (2 * c) :=
      mul_le_mul hE_absU hbd_df (integral_nonneg fun ω => hnonneg_df (Y ω)) (by norm_num)
    linarith [hbd_Ydf]
  -- Step 2: Decompose Z = a * X + b * Y + W with W ⟂ (X, Y)
  let a := (ρ_XZ - ρ_XY * ρ_YZ) / (1 - ρ_XY ^ 2)
  let b := (ρ_YZ - ρ_XY * ρ_XZ) / (1 - ρ_XY ^ 2)
  let W : Ω → ℝ := fun ω => Z ω - a * X ω - b * Y ω
  let L_WXY : ℝ × ℝ × ℝ →L[ℝ] (Unit → ℝ) × (Fin 2 → ℝ) :=
    { toLinearMap :=
        { toFun := fun p => (fun _ => p.2.2 - a * p.1 - b * p.2.1, ![p.1, p.2.1])
          map_add' := fun p q => by
            ext i
            · simp; ring
            · fin_cases i <;> simp
          map_smul' := fun r p => by
            ext i
            · simp; ring
            · fin_cases i <;> simp }
      cont := by fun_prop }
  have hWXY_g : HasGaussianLaw
      (fun ω => (fun _ : Unit => W ω, fun j : Fin 2 => if j = 0 then X ω else Y ω)) P := by
    refine (hXYZ.map_of_measurable L_WXY L_WXY.continuous.measurable).congr ?_
    refine ae_of_all _ fun ω => ?_
    ext i
    · rfl
    · fin_cases i <;> rfl
  let L_W : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun p => p.2.2 - a * p.1 - b * p.2.1
          map_add' := fun p q => by simp; ring
          map_smul' := fun r p => by simp; ring }
      cont := by fun_prop }
  have hW_g : HasGaussianLaw W P :=
    hXYZ.map_of_measurable L_W L_W.continuous.measurable
  have hcov_WX : cov[W, X; P] = 0 := by
    have hW_eq : W = (Z - fun ω => a * X ω) - (fun ω => b * Y ω) := rfl
    rw [hW_eq, covariance_sub_left (hZ_m2.sub (hX_m2.const_mul a)) (hY_m2.const_mul b) hX_m2,
      covariance_sub_left hZ_m2 (hX_m2.const_mul a) hX_m2,
      covariance_const_mul_left, covariance_const_mul_left,
      covariance_self hX_g.aemeasurable, covariance_comm Z X, covariance_comm Y X, hVX]
    dsimp [a, b, ρ_XY, ρ_YZ, ρ_XZ]
    have hden_ne' : 1 - cov[X, Y; P] ^ 2 ≠ 0 := hden_ne
    field_simp [hden_ne']
    ring
  have hcov_WY : cov[W, Y; P] = 0 := by
    have hW_eq : W = (Z - fun ω => a * X ω) - (fun ω => b * Y ω) := rfl
    rw [hW_eq, covariance_sub_left (hZ_m2.sub (hX_m2.const_mul a)) (hY_m2.const_mul b) hY_m2,
      covariance_sub_left hZ_m2 (hX_m2.const_mul a) hY_m2,
      covariance_const_mul_left, covariance_const_mul_left,
      covariance_self hY_g.aemeasurable, covariance_comm Z Y, hVY]
    dsimp [a, b, ρ_XY, ρ_YZ, ρ_XZ]
    have hden_ne' : 1 - cov[X, Y; P] ^ 2 ≠ 0 := hden_ne
    field_simp [hden_ne']
    ring
  have hW_indep_XY_fn : W ⟂ᵢ[P] (fun ω => (X ω, Y ω)) := by
    have hind := hWXY_g.indepFun_of_covariance_eval fun _ j => by
      fin_cases j
      · exact hcov_WX
      · exact hcov_WY
    exact hind.comp (measurable_pi_apply ())
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hEW : P[W] = 0 := by
    change P[fun ω => (Z ω - a * X ω) - b * Y ω] = 0
    have hsub1 : P[fun ω => (Z ω - a * X ω) - b * Y ω] =
        P[fun ω => Z ω - a * X ω] - P[fun ω => b * Y ω] :=
      integral_sub (hZ_g.integrable.sub (hX_g.integrable.const_mul a)) (hY_g.integrable.const_mul b)
    have hsub2 : P[fun ω => Z ω - a * X ω] = P[Z] - P[fun ω => a * X ω] :=
      integral_sub hZ_g.integrable (hX_g.integrable.const_mul a)
    rw [hsub1, hsub2, integral_const_mul, integral_const_mul, hEZ, hEX, hEY]
    ring
  let gXY : ℝ × ℝ → ℝ := fun p => f p.1 * deriv f p.2
  have hgXY_meas : Measurable gXY :=
    (hf_diff.continuous.comp continuous_fst).measurable.mul
      (hmeas_df.comp continuous_snd.measurable)
  have hW_indep_g : (fun ω => gXY (X ω, Y ω)) ⟂ᵢ[P] W :=
    (hW_indep_XY_fn.symm).comp hgXY_meas measurable_id
  have hgXY_int : Integrable (fun ω => f (X ω) * deriv f (Y ω)) P := by
    refine (hP_df.const_mul c).mono'
      ((hgXY_meas.comp_aemeasurable (hX_g.aemeasurable.prodMk hY_g.aemeasurable)).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg_df (Y ω))]
    exact mul_le_mul_of_nonneg_right (hf_bdd (X ω)) (hnonneg_df (Y ω))
  have hgW_int : Integrable (fun ω => f (X ω) * deriv f (Y ω) * W ω) P :=
    hW_indep_g.integrable_mul hgXY_int hW_g.integrable
  have hgW_zero : P[fun ω => f (X ω) * deriv f (Y ω) * W ω] = 0 := by
    have hmul := hW_indep_g.integral_mul_eq_mul_integral hgXY_int.aestronglyMeasurable
      hW_g.integrable.aestronglyMeasurable
    change P[(fun ω => gXY (X ω, Y ω)) * W] = 0
    rw [hmul, hEW, mul_zero]
  have hgX_int : Integrable (fun ω => f (X ω) * deriv f (Y ω) * X ω) P := by
    refine (hX_df_int.const_mul c).mono'
      (((hgXY_meas.comp_aemeasurable (hX_g.aemeasurable.prodMk hY_g.aemeasurable)).mul hX_g.aemeasurable).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnonneg_df (Y ω))]
    calc
      |f (X ω)| * deriv f (Y ω) * |X ω| ≤ c * deriv f (Y ω) * |X ω| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd (X ω)) (hnonneg_df (Y ω))) (abs_nonneg _)
      _ = c * (|X ω| * deriv f (Y ω)) := by ring
  have hgY_int : Integrable (fun ω => f (X ω) * deriv f (Y ω) * Y ω) P := by
    refine (hP_Ydf.const_mul c).mono'
      (((hgXY_meas.comp_aemeasurable (hX_g.aemeasurable.prodMk hY_g.aemeasurable)).mul hY_g.aemeasurable).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnonneg_df (Y ω))]
    calc
      |f (X ω)| * deriv f (Y ω) * |Y ω| ≤ c * deriv f (Y ω) * |Y ω| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd (X ω)) (hnonneg_df (Y ω))) (abs_nonneg _)
      _ = c * (|Y ω| * deriv f (Y ω)) := by ring
  have hbd_gX : |P[fun ω => f (X ω) * deriv f (Y ω) * X ω]| ≤ 4 * c ^ 2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : P[fun ω => |f (X ω) * deriv f (Y ω) * X ω|] ≤
        P[fun ω => c * (|X ω| * deriv f (Y ω))] := by
      refine integral_mono hgX_int.abs (hX_df_int.const_mul c) fun ω => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hnonneg_df (Y ω))]
      calc
        |f (X ω)| * deriv f (Y ω) * |X ω| ≤ c * deriv f (Y ω) * |X ω| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd (X ω)) (hnonneg_df (Y ω))) (abs_nonneg _)
        _ = c * (|X ω| * deriv f (Y ω)) := by ring
    rw [integral_const_mul] at hle
    exact hle.trans (by nlinarith)
  have hbd_gY : |P[fun ω => f (X ω) * deriv f (Y ω) * Y ω]| ≤ 2 * c ^ 2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : P[fun ω => |f (X ω) * deriv f (Y ω) * Y ω|] ≤
        P[fun ω => c * (|Y ω| * deriv f (Y ω))] := by
      refine integral_mono hgY_int.abs (hP_Ydf.const_mul c) fun ω => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hnonneg_df (Y ω))]
      calc
        |f (X ω)| * deriv f (Y ω) * |Y ω| ≤ c * deriv f (Y ω) * |Y ω| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd (X ω)) (hnonneg_df (Y ω))) (abs_nonneg _)
        _ = c * (|Y ω| * deriv f (Y ω)) := by ring
    rw [integral_const_mul] at hle
    exact hle.trans (by nlinarith)
  have hZ_decomp : P[fun ω => f (X ω) * deriv f (Y ω) * Z ω] =
      a * P[fun ω => f (X ω) * deriv f (Y ω) * X ω] +
        b * P[fun ω => f (X ω) * deriv f (Y ω) * Y ω] := by
    have heq1 : P[fun ω => f (X ω) * deriv f (Y ω) * Z ω] =
        ∫ ω, (a * (f (X ω) * deriv f (Y ω) * X ω) +
          b * (f (X ω) * deriv f (Y ω) * Y ω)) +
          f (X ω) * deriv f (Y ω) * W ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp [W]; ring
    have hint1 : ∫ ω, (a * (f (X ω) * deriv f (Y ω) * X ω) +
          b * (f (X ω) * deriv f (Y ω) * Y ω)) +
          f (X ω) * deriv f (Y ω) * W ω ∂P =
        (∫ ω, a * (f (X ω) * deriv f (Y ω) * X ω) +
          b * (f (X ω) * deriv f (Y ω) * Y ω) ∂P) +
          P[fun ω => f (X ω) * deriv f (Y ω) * W ω] :=
      integral_add ((hgX_int.const_mul a).add (hgY_int.const_mul b)) hgW_int
    have hint2 : ∫ ω, a * (f (X ω) * deriv f (Y ω) * X ω) +
          b * (f (X ω) * deriv f (Y ω) * Y ω) ∂P =
        P[fun ω => a * (f (X ω) * deriv f (Y ω) * X ω)] +
          P[fun ω => b * (f (X ω) * deriv f (Y ω) * Y ω)] :=
      integral_add (hgX_int.const_mul a) (hgY_int.const_mul b)
    rw [heq1, hint1, hint2, integral_const_mul, integral_const_mul, hgW_zero, add_zero]
  rw [hZ_decomp]
  calc
    |a * P[fun ω => f (X ω) * deriv f (Y ω) * X ω] +
        b * P[fun ω => f (X ω) * deriv f (Y ω) * Y ω]|
        ≤ |a * P[fun ω => f (X ω) * deriv f (Y ω) * X ω]| +
          |b * P[fun ω => f (X ω) * deriv f (Y ω) * Y ω]| := abs_add_le _ _
    _ = |a| * |P[fun ω => f (X ω) * deriv f (Y ω) * X ω]| +
          |b| * |P[fun ω => f (X ω) * deriv f (Y ω) * Y ω]| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * (4 * c ^ 2) + |b| * (2 * c ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hbd_gX (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hbd_gY (abs_nonneg _))
    _ = ((4 * |ρ_XZ - ρ_XY * ρ_YZ| + 2 * |ρ_YZ - ρ_XY * ρ_XZ|) / (1 - ρ_XY ^ 2)) * c ^ 2 := by
        dsimp [a, b]
        rw [abs_div, abs_div, abs_of_pos hden_pos]
        ring

end P_mo_269402

theorem OMA.solution : type_of% @OMA.S_mo_269402.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P X Y Z hXYZ hEX hEY hEZ hVX hVY hVZ hρ f c hf_diff hf_mono _ hf_bdd
    exact P_mo_269402.main_bound_of_lt_one P X Y Z hXYZ hEX hEY hEZ hVX hVY hVZ hρ
      hf_diff hf_mono hf_bdd
  · intro f c hf_diff hf_mono _ hf_bdd ε hε
    have hc0 : 0 ≤ c := le_trans (abs_nonneg (f 0)) (hf_bdd 0)
    refine ⟨min (1 / 2) (ε / (15 * c ^ 2 + 1)), ?_, ?_⟩
    · positivity
    · intro Ω _ P X Y Z hXYZ hEX hEY hEZ hVX hVY hVZ hρXY hρYZ hρXZ
      have hρ_half : |cov[X, Y; P]| ≤ 1 / 2 := le_trans hρXY.le (min_le_left _ _)
      have hρ_lt : |cov[X, Y; P]| < 1 := lt_of_le_of_lt hρ_half (by norm_num)
      have hbound := P_mo_269402.main_bound_of_lt_one P X Y Z hXYZ hEX hEY hEZ hVX hVY hVZ
        hρ_lt hf_diff hf_mono hf_bdd
      have hden : (3 : ℝ) / 4 ≤ 1 - cov[X, Y; P] ^ 2 := by
        have hsq : cov[X, Y; P] ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg cov[X, Y; P]]) hρ_half
        linarith
      have h1 : |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]| ≤
          |cov[X, Z; P]| + 1 / 2 * |cov[Y, Z; P]| := by
        calc
          |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]|
              ≤ |cov[X, Z; P]| + |cov[X, Y; P] * cov[Y, Z; P]| := abs_sub _ _
          _ = |cov[X, Z; P]| + |cov[X, Y; P]| * |cov[Y, Z; P]| := by rw [abs_mul]
          _ ≤ |cov[X, Z; P]| + (1 / 2) * |cov[Y, Z; P]| := by gcongr
      have h2 : |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]| ≤
          |cov[Y, Z; P]| + 1 / 2 * |cov[X, Z; P]| := by
        calc
          |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]|
              ≤ |cov[Y, Z; P]| + |cov[X, Y; P] * cov[X, Z; P]| := abs_sub _ _
          _ = |cov[Y, Z; P]| + |cov[X, Y; P]| * |cov[X, Z; P]| := by rw [abs_mul]
          _ ≤ |cov[Y, Z; P]| + (1 / 2) * |cov[X, Z; P]| := by gcongr
      have hnum : 4 * |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]| +
          2 * |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]| ≤
          5 * (|cov[X, Z; P]| + |cov[Y, Z; P]|) :=
        by linarith [abs_nonneg cov[Y, Z; P]]
      have hfrac : (4 * |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]| +
          2 * |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]|) /
          (1 - cov[X, Y; P] ^ 2) ≤ 7 * (|cov[X, Z; P]| + |cov[Y, Z; P]|) := by
        rw [div_le_iff₀ (by linarith)]
        have hsum_nn : 0 ≤ |cov[X, Z; P]| + |cov[Y, Z; P]| := by positivity
        nlinarith
      have hsum_lt : |cov[X, Z; P]| + |cov[Y, Z; P]| < 2 * (ε / (15 * c ^ 2 + 1)) := by
        have hXZ : |cov[X, Z; P]| < ε / (15 * c ^ 2 + 1) :=
          lt_of_lt_of_le hρXZ (min_le_right _ _)
        have hYZ : |cov[Y, Z; P]| < ε / (15 * c ^ 2 + 1) :=
          lt_of_lt_of_le hρYZ (min_le_right _ _)
        linarith
      have hprod : 7 * (|cov[X, Z; P]| + |cov[Y, Z; P]|) * c ^ 2 < ε := by
        have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
        have hden_pos' : (0 : ℝ) < 15 * c ^ 2 + 1 := by positivity
        have hle1 : 7 * (|cov[X, Z; P]| + |cov[Y, Z; P]|) * c ^ 2 ≤
            14 * (ε / (15 * c ^ 2 + 1)) * c ^ 2 := by nlinarith
        have hlt2 : 14 * (ε / (15 * c ^ 2 + 1)) * c ^ 2 < ε := by
          rw [show 14 * (ε / (15 * c ^ 2 + 1)) * c ^ 2 =
            ε * (14 * c ^ 2 / (15 * c ^ 2 + 1)) by ring]
          have hrat : 14 * c ^ 2 / (15 * c ^ 2 + 1) < 1 := by
            rw [div_lt_one hden_pos']; linarith
          nlinarith
        exact lt_of_le_of_lt hle1 hlt2
      exact lt_of_le_of_lt (hbound.trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg c))) hprod
