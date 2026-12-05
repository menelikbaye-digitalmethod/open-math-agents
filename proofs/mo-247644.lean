import OMAStatements.S_mo_247644

namespace MO247644

open MeasureTheory ProbabilityTheory

lemma gaussianReal_zero_singleton : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  have hno : NullSingletonClass (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  exact measure_singleton 0

lemma gaussianReal_Ioi_eq_half : gaussianReal 0 1 (Set.Ioi 0) = 2⁻¹ := by
  let γ := gaussianReal 0 1
  have hneg : γ (Set.Ioi 0) = γ (Set.Iio 0) := by
    have hmap : γ = Measure.map (fun x : ℝ => -x) γ := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1)).symm
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext x; simp
    calc
      γ (Set.Ioi 0) = (Measure.map (fun x : ℝ => -x) γ) (Set.Ioi 0) := by
        conv_lhs => rw [hmap]
      _ = γ (Set.Iio 0) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
  have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    rcases lt_trichotomy x 0 with h | h | h
    · simp [ne_of_lt h]
    · simp [h]
    · simp [ne_of_gt h]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
    Set.disjoint_left.mpr fun x (h1 : 0 < x) (h2 : x < 0) => lt_asymm h1 h2
  have hsum : γ (Set.Ioi 0) + γ (Set.Iio 0) = 1 := by
    rw [← measure_union hdisj measurableSet_Iio, hunion,
      measure_compl (measurableSet_singleton 0) (measure_ne_top γ _),
      measure_univ, gaussianReal_zero_singleton, tsub_zero]
  rw [← hneg, ← two_mul] at hsum
  have hne2 : (2 : ENNReal) ≠ 0 := by norm_num
  have htop2 : (2 : ENNReal) ≠ ⊤ := by norm_num
  calc
    γ (Set.Ioi 0) = 2⁻¹ * (2 * γ (Set.Ioi 0)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne2 htop2, one_mul]
    _ = 2⁻¹ := by rw [hsum, mul_one]

lemma gaussianReal_Iio_eq_half : gaussianReal 0 1 (Set.Iio 0) = 2⁻¹ := by
  have hmap : gaussianReal 0 1 = Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1)).symm
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
  calc
    gaussianReal 0 1 (Set.Iio 0)
        = (Measure.map (fun x : ℝ => -x) (gaussianReal 0 1)) (Set.Ioi 0) := by
      rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
    _ = gaussianReal 0 1 (Set.Ioi 0) := by rw [← hmap]
    _ = 2⁻¹ := gaussianReal_Ioi_eq_half

lemma gaussianReal_Ici_eq_half : gaussianReal 0 1 (Set.Ici 0) = 2⁻¹ := by
  have hunion : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [hunion, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Ioi)
    (measurableSet_singleton 0), gaussianReal_zero_singleton, add_zero, gaussianReal_Ioi_eq_half]

lemma gaussianReal_Iic_eq_half : gaussianReal 0 1 (Set.Iic 0) = 2⁻¹ := by
  have hunion : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [hunion, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
    (measurableSet_singleton 0), gaussianReal_zero_singleton, add_zero, gaussianReal_Iio_eq_half]

lemma integrable_sq_gaussianReal : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have hmem := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  simpa using hmem

lemma integral_sq_gaussianReal : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by
    exact_mod_cast variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have hv' := variance_eq_integral (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
    measurable_id.aemeasurable
  rw [hv', show (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal] at hv
  simpa using hv

lemma integrable_abs_gaussianReal : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

lemma measurable_gaussianPDF01 : Measurable (gaussianPDF 0 1) := by
  rw [gaussianPDF_def, gaussianPDFReal_def]
  fun_prop

lemma integral_abs_gaussianReal : ∫ x : ℝ, |x| ∂gaussianReal 0 1 = Real.sqrt (2 / Real.pi) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul measurable_gaussianPDF01
      (ae_of_all _ fun x => by simp [gaussianPDF_def])]
  have hdens : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • |x|) =
      fun x : ℝ => |x| * gaussianPDFReal 0 1 x := by
    ext x
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul, mul_comm]
  rw [hdens]
  have h_pos_int : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) volume := by
    have hbd : Integrable (fun x : ℝ => |x| * gaussianPDFReal 0 1 x) volume := by
      have h_id_int : Integrable (fun x : ℝ => |x|)
          (volume.withDensity (gaussianPDF 0 1)) := by
        rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
        exact integrable_abs_gaussianReal
      rw [integrable_withDensity_iff measurable_gaussianPDF01
        (ae_of_all _ fun x => by simp [gaussianPDF_def])] at h_id_int
      refine h_id_int.congr (ae_of_all _ fun x => ?_)
      simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
    have hscale : IntegrableOn (fun x : ℝ => (√(2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)))
        (Set.Ioi 0) volume := by
      refine hbd.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
        abs_of_pos (Set.mem_Ioi.mp hx)]
      ring
    have h2 : IntegrableOn (fun x : ℝ =>
        √(2 * Real.pi) * ((√(2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2))))
        (Set.Ioi 0) volume := hscale.const_mul (√(2 * Real.pi))
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]
  have h_ftc : ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-x ^ 2 / 2) = 1 := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have hd := (hasDerivAt_pow 2 x).neg.div_const 2
        have hval : -(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2 = -x := by norm_num; ring
        exact hval ▸ hd
      have h2 := h1.exp.neg
      have hval2 : -(Real.exp (-x ^ 2 / 2) * -x) = x * Real.exp (-x ^ 2 / 2) := by ring
      exact hval2 ▸ h2
    have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun t : ℝ => -t ^ 2 / 2) Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atTop_atBot]
        intro b
        refine ⟨Real.sqrt (2 * max (-b) 0) + 1, fun t ht => ?_⟩
        have h1 : Real.sqrt (2 * max (-b) 0) < t := by linarith
        have h2 : 2 * max (-b) 0 ≤ t ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 2 * max (-b) 0 by positivity)
          nlinarith [Real.sqrt_nonneg (2 * max (-b) 0)]
        linarith [le_max_left (-b) 0]
      simpa using (Real.tendsto_exp_atBot.comp hsq).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h_pos_int htend]
    norm_num
  have h_pos_part : ∫ x : ℝ in Set.Ici 0, |x| * gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi]
    have heq : Set.EqOn (fun x : ℝ => |x| * gaussianPDFReal 0 1 x)
        (fun x : ℝ => (√(2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2))) (Set.Ioi 0) := by
      intro x hx
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
        abs_of_pos (Set.mem_Ioi.mp hx)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, h_ftc, mul_one]
  have h_neg_part : ∫ x : ℝ in Set.Iio 0, |x| * gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ := by
    have hmap : Measure.map Neg.neg volume = (volume : Measure ℝ) :=
      (Measure.measurePreserving_neg volume).map_eq
    have heven : ∀ x : ℝ, |-x| * gaussianPDFReal 0 1 (-x) = |x| * gaussianPDFReal 0 1 x := by
      intro x
      simp [gaussianPDFReal_def]
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    have hm_int : AEStronglyMeasurable (fun x : ℝ => |x| * gaussianPDFReal 0 1 x)
        (volume.restrict (Set.Ioi 0)) := by
      refine (continuous_abs.mul ?_).aestronglyMeasurable
      rw [gaussianPDFReal_def]
      fun_prop
    have hmap_res : Measure.map Neg.neg (volume.restrict (Set.Iio (0 : ℝ))) =
        volume.restrict (Set.Ioi (0 : ℝ)) := by
      conv_rhs => rw [← hmap]
      rw [Measure.restrict_map measurable_neg measurableSet_Ioi, hpre]
    calc
      ∫ x : ℝ in Set.Iio 0, |x| * gaussianPDFReal 0 1 x
          = ∫ x : ℝ in Set.Iio 0, |-x| * gaussianPDFReal 0 1 (-x) :=
        integral_congr_ae (ae_of_all _ fun x => (heven x).symm)
      _ = ∫ x : ℝ in Set.Ioi 0, |x| * gaussianPDFReal 0 1 x := by
        rw [← hmap_res]
        exact (integral_map measurable_neg.aemeasurable (hmap_res ▸ hm_int)).symm
      _ = ∫ x : ℝ in Set.Ici 0, |x| * gaussianPDFReal 0 1 x :=
        (integral_Ici_eq_integral_Ioi).symm
      _ = (√(2 * Real.pi))⁻¹ := h_pos_part
  have hfull_int : Integrable (fun x : ℝ => |x| * gaussianPDFReal 0 1 x) volume := by
    have h1 := integrable_abs_gaussianReal
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff measurable_gaussianPDF01
        (ae_of_all _ fun x => by simp [gaussianPDF_def])] at h1
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  have hsplit : ∫ x : ℝ, |x| * gaussianPDFReal 0 1 x =
      (∫ x in Set.Iio 0, |x| * gaussianPDFReal 0 1 x) +
        (∫ x in Set.Ici 0, |x| * gaussianPDFReal 0 1 x) := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
      Set.disjoint_left.mpr fun x (h1 : x < 0) (h2 : 0 ≤ x) => not_lt_of_ge h2 h1
    rw [← setIntegral_union hdisj measurableSet_Ici hfull_int.integrableOn hfull_int.integrableOn,
      Set.Iio_union_Ici, setIntegral_univ]
  rw [hsplit, h_neg_part, h_pos_part, ← two_mul]
  have hsq : (2 * (√(2 * Real.pi))⁻¹) ^ 2 = 2 / Real.pi := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma integrable_prod_mul_of_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hlaw : Measure.map (fun ω => (U ω, V ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1))
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_int : Integrable f (gaussianReal 0 1)) (hg_int : Integrable g (gaussianReal 0 1)) :
    Integrable (fun ω => f (U ω) * g (V ω)) P ∧
      ∫ ω, f (U ω) * g (V ω) ∂P =
        (∫ x, f x ∂gaussianReal 0 1) * (∫ y, g y ∂gaussianReal 0 1) := by
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hf_int.mul_prod hg_int
  have hint : Integrable (fun ω => f (U ω) * g (V ω)) P := by
    rw [← hlaw] at hprod
    exact (integrable_map_measure (hf.comp measurable_fst |>.mul (hg.comp measurable_snd)).aestronglyMeasurable
      (hU.prodMk hV).aemeasurable).mp hprod
  refine ⟨hint, ?_⟩
  have hmap := integral_map (μ := P) (hU.prodMk hV).aemeasurable
    (hf.comp measurable_fst |>.mul (hg.comp measurable_snd)).aestronglyMeasurable
  rw [hlaw] at hmap
  simpa [integral_prod_mul] using hmap.symm

lemma pair_law_XZ :
    let γ := gaussianReal 0 1
    let P := γ.prod (γ.prod γ)
    Measure.map (fun p : ℝ × ℝ × ℝ => (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) P =
      γ.prod γ := by
  intro γ P
  have hm : Measurable (fun p : ℝ × ℝ × ℝ =>
      (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) := by
    refine measurable_fst.prodMk ?_
    refine (Measurable.ite (measurableSet_le measurable_const (measurable_fst.mul (measurable_fst.comp measurable_snd)))
      measurable_const measurable_const).mul ?_
    exact continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)
  symm
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS]
  have hind : P ((fun p : ℝ × ℝ × ℝ =>
      (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) ⁻¹' S) =
      ∫⁻ p : ℝ × ℝ × ℝ, S.indicator (fun _ => (1 : ENNReal))
        (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|) ∂P := by
    rw [← Measure.map_apply hm hS, ← setLIntegral_one S, ← lintegral_indicator hS,
      lintegral_map (measurable_const.indicator hS) hm]
  have hind2 : (γ.prod γ) S =
      ∫⁻ q : ℝ × ℝ, S.indicator (fun _ => (1 : ENNReal)) q ∂(γ.prod γ) := by
    rw [lintegral_indicator hS, setLIntegral_one]
  rw [hind, hind2]
  have hm_ind : Measurable (fun p : ℝ × ℝ × ℝ =>
      S.indicator (fun _ => (1 : ENNReal))
        (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) :=
    (measurable_const.indicator hS).comp hm
  rw [lintegral_prod _ hm_ind.aemeasurable]
  conv_lhs =>
    rw [lintegral_prod _ (measurable_const.indicator hS).aemeasurable]
  refine lintegral_congr_ae ?_
  have hne0 : ∀ᵐ x ∂γ, x ≠ 0 := by
    rw [ae_iff]
    simpa using gaussianReal_zero_singleton
  filter_upwards [hne0] with x hx
  have hm_inner : Measurable (fun q : ℝ × ℝ =>
      S.indicator (fun _ => (1 : ENNReal)) (x, (if 0 ≤ x * q.1 then (1 : ℝ) else -1) * |q.2|)) := by
    refine (measurable_const.indicator hS).comp (measurable_const.prodMk ?_)
    exact (Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_fst))
      measurable_const measurable_const).mul (continuous_abs.measurable.comp measurable_snd)
  rw [lintegral_prod _ hm_inner.aemeasurable]
  have hsplit_y : ∀ y : ℝ,
      (∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal))
        (x, (if 0 ≤ x * y then (1 : ℝ) else -1) * |w|) ∂γ) =
      if 0 ≤ x * y then ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, |w|) ∂γ
      else ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, -|w|) ∂γ := by
    intro y
    by_cases hy : 0 ≤ x * y <;> simp [hy]
  simp_rw [hsplit_y]
  have hmeas_y : MeasurableSet {y : ℝ | 0 ≤ x * y} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have hy_half : γ {y : ℝ | 0 ≤ x * y} = 2⁻¹ ∧ γ {y : ℝ | 0 ≤ x * y}ᶜ = 2⁻¹ := by
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · have hset1 : {y : ℝ | 0 ≤ x * y} = Set.Iic 0 := by
        ext y; simp [mul_nonneg_iff, hxlt.not_ge, hxlt.le]
      have hset2 : ({y : ℝ | 0 ≤ x * y})ᶜ = Set.Ioi 0 := by
        rw [hset1]; ext y; simp
      exact ⟨by rw [hset1, gaussianReal_Iic_eq_half], by rw [hset2, gaussianReal_Ioi_eq_half]⟩
    · have hset1 : {y : ℝ | 0 ≤ x * y} = Set.Ici 0 := by
        ext y; simp [mul_nonneg_iff, hxgt.le, hxgt.not_ge]
      have hset2 : ({y : ℝ | 0 ≤ x * y})ᶜ = Set.Iio 0 := by
        rw [hset1]; ext y; simp
      exact ⟨by rw [hset1, gaussianReal_Ici_eq_half], by rw [hset2, gaussianReal_Iio_eq_half]⟩
  conv_rhs => rw [← lintegral_add_compl _ hmeas_y]
  have hc1 : ∫⁻ y in {y : ℝ | 0 ≤ x * y},
      (if 0 ≤ x * y then ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, |w|) ∂γ
       else ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, -|w|) ∂γ) ∂γ =
      (∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, |w|) ∂γ) * 2⁻¹ := by
    refine (setLIntegral_congr_fun hmeas_y fun y hy => if_pos hy).trans ?_
    rw [setLIntegral_const, hy_half.1]
  have hc2 : ∫⁻ y in ({y : ℝ | 0 ≤ x * y})ᶜ,
      (if 0 ≤ x * y then ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, |w|) ∂γ
       else ∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, -|w|) ∂γ) ∂γ =
      (∫⁻ w : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, -|w|) ∂γ) * 2⁻¹ := by
    refine (setLIntegral_congr_fun hmeas_y.compl fun y hy => if_neg hy).trans ?_
    rw [setLIntegral_const, hy_half.2]
  rw [hc1, hc2]
  let f : ℝ → ENNReal := fun w => S.indicator (fun _ => (1 : ENNReal)) (x, w)
  have hf_meas : Measurable f := (measurable_const.indicator hS).comp (measurable_const.prodMk measurable_id)
  have hneg_γ : Measure.map (fun w : ℝ => -w) γ = γ := by
    simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hunion_ne0 : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext w
    rcases lt_trichotomy w 0 with h | h | h
    · simp [ne_of_lt h]
    · simp [h]
    · simp [ne_of_gt h]
  have hsplit_zero : ∀ g : ℝ → ENNReal,
      ∫⁻ w : ℝ, g w ∂γ = (∫⁻ w in Set.Iio 0, g w ∂γ) + (∫⁻ w in Set.Ioi 0, g w ∂γ) := by
    intro g
    rw [← lintegral_union (A := Set.Iio 0) (B := Set.Ioi 0) measurableSet_Ioi
        (Set.disjoint_left.mpr fun w h1 h2 => lt_asymm h1 h2),
      hunion_ne0, ← lintegral_add_compl g (measurableSet_singleton 0),
      Measure.restrict_singleton, gaussianReal_zero_singleton, zero_smul,
      lintegral_zero_measure, zero_add]
  have hpos_eq : ∫⁻ w : ℝ, f |w| ∂γ = 2 * ∫⁻ w in Set.Ioi 0, f w ∂γ := by
    have h1 : ∫⁻ w in Set.Ioi 0, f |w| ∂γ = ∫⁻ w in Set.Ioi 0, f w ∂γ :=
      setLIntegral_congr_fun measurableSet_Ioi fun w hw => by simp [abs_of_pos (Set.mem_Ioi.mp hw)]
    have h2 : ∫⁻ w in Set.Iio 0, f |w| ∂γ = ∫⁻ w in Set.Ioi 0, f w ∂γ := by
      have hpre : (fun w : ℝ => -w) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext w; simp
      have h_eq : ∫⁻ w in Set.Iio 0, f |w| ∂γ = ∫⁻ w in Set.Iio 0, f (-w) ∂γ :=
        setLIntegral_congr_fun measurableSet_Iio fun w hw => by
          simp [abs_of_neg (Set.mem_Iio.mp hw)]
      rw [h_eq]
      conv_rhs =>
        rw [← hneg_γ, Measure.restrict_map measurable_neg measurableSet_Ioi, hpre,
          lintegral_map hf_meas measurable_neg]
    rw [hsplit_zero (fun w => f |w|), h1, h2, ← two_mul]
  have hneg_eq : ∫⁻ w : ℝ, f (-|w|) ∂γ = 2 * ∫⁻ w in Set.Iio 0, f w ∂γ := by
    have h1 : ∫⁻ w in Set.Iio 0, f (-|w|) ∂γ = ∫⁻ w in Set.Iio 0, f w ∂γ :=
      setLIntegral_congr_fun measurableSet_Iio fun w hw => by
        simp [abs_of_neg (Set.mem_Iio.mp hw)]
    have h2 : ∫⁻ w in Set.Ioi 0, f (-|w|) ∂γ = ∫⁻ w in Set.Iio 0, f w ∂γ := by
      have hpre : (fun w : ℝ => -w) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext w; simp
      have h_eq : ∫⁻ w in Set.Ioi 0, f (-|w|) ∂γ = ∫⁻ w in Set.Ioi 0, f (-w) ∂γ :=
        setLIntegral_congr_fun measurableSet_Ioi fun w hw => by
          simp [abs_of_pos (Set.mem_Ioi.mp hw)]
      rw [h_eq]
      conv_rhs =>
        rw [← hneg_γ, Measure.restrict_map measurable_neg measurableSet_Iio, hpre,
          lintegral_map hf_meas measurable_neg]
    rw [hsplit_zero (fun w => f (-|w|)), h1, h2, ← two_mul]
  change ∫⁻ w : ℝ, f w ∂γ = (∫⁻ w : ℝ, f |w| ∂γ) * 2⁻¹ + (∫⁻ w : ℝ, f (-|w|) ∂γ) * 2⁻¹
  have hmul2 : ∀ a : ENNReal, (2 * a) * 2⁻¹ = a := fun a => by
    rw [mul_comm 2 a, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  rw [hpos_eq, hneg_eq, hmul2, hmul2, add_comm, ← hsplit_zero f]

end MO247644

open MeasureTheory ProbabilityTheory MO247644 in
theorem OMA.solution : type_of% @OMA.S_mo_247644.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ X Y Z hX hY hZ hXY hYZ hZX
    have hX2Y := integrable_prod_mul_of_law P hX hY hXY
      (by fun_prop : Measurable fun x : ℝ => x ^ 2)
      continuous_abs.measurable integrable_sq_gaussianReal integrable_abs_gaussianReal
    have hZ2Y := integrable_prod_mul_of_law P hZ hY (by
      have hswap := congr_arg (Measure.map Prod.swap) hYZ
      rw [Measure.map_map measurable_swap (hY.prodMk hZ), Measure.prod_swap] at hswap
      exact hswap) (by fun_prop : Measurable fun x : ℝ => x ^ 2) continuous_abs.measurable
      integrable_sq_gaussianReal integrable_abs_gaussianReal
    have h_dom : Integrable (fun ω => (X ω ^ 2 * |Y ω| + Z ω ^ 2 * |Y ω|) / 2) P :=
      (hX2Y.1.add hZ2Y.1).div_const 2
    have h_bound : ∀ ω, ‖X ω * Y ω * Z ω‖ ≤ (X ω ^ 2 * |Y ω| + Z ω ^ 2 * |Y ω|) / 2 := by
      intro ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hsq := two_mul_le_add_sq (|X ω|) (|Z ω|)
      have hsq' : 2 * (|X ω| * |Z ω|) ≤ X ω ^ 2 + Z ω ^ 2 := by
        simpa [sq_abs, mul_assoc] using hsq
      have hmul := mul_le_mul_of_nonneg_right hsq' (abs_nonneg (Y ω))
      linarith
    have h_int : Integrable (fun ω => X ω * Y ω * Z ω) P :=
      h_dom.mono' (hX.mul hY |>.mul hZ).aestronglyMeasurable (ae_of_all _ h_bound)
    refine ⟨h_int, ?_⟩
    have h_le : ∀ ω, X ω * Y ω * Z ω ≤ (X ω ^ 2 * |Y ω| + Z ω ^ 2 * |Y ω|) / 2 := fun ω =>
      le_trans (le_abs_self _) (h_bound ω)
    calc
      ∫ ω, X ω * Y ω * Z ω ∂P
          ≤ ∫ ω, (X ω ^ 2 * |Y ω| + Z ω ^ 2 * |Y ω|) / 2 ∂P :=
        integral_mono h_int h_dom h_le
      _ = (∫ ω, X ω ^ 2 * |Y ω| ∂P + ∫ ω, Z ω ^ 2 * |Y ω| ∂P) / 2 := by
        rw [integral_div, integral_add hX2Y.1 hZ2Y.1]
      _ = Real.sqrt (2 / Real.pi) := by
        rw [hX2Y.2, hZ2Y.2, integral_sq_gaussianReal, integral_abs_gaussianReal, one_mul]
        ring
  · let γ := gaussianReal 0 1
    let P : Measure (ℝ × ℝ × ℝ) := γ.prod (γ.prod γ)
    let X : ℝ × ℝ × ℝ → ℝ := fun p => p.1
    let Y : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1
    let Z : ℝ × ℝ × ℝ → ℝ := fun p => (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|
    have hX : Measurable X := measurable_fst
    have hY : Measurable Y := measurable_fst.comp measurable_snd
    have hZ : Measurable Z :=
      (Measurable.ite (measurableSet_le measurable_const (hX.mul hY))
        measurable_const measurable_const).mul
        (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))
    have hXY : Measure.map (fun p => (X p, Y p)) P = γ.prod γ := by
      have hcomm : (fun p : ℝ × ℝ × ℝ => (X p, Y p)) = Prod.map id Prod.fst := rfl
      rw [hcomm]
      exact ((MeasurePreserving.id γ).prod (measurePreserving_fst (μ := γ) (ν := γ))).map_eq
    have hXZ : Measure.map (fun p => (X p, Z p)) P = γ.prod γ := pair_law_XZ
    have hZX : Measure.map (fun p => (Z p, X p)) P = γ.prod γ := by
      have hswap := congr_arg (Measure.map Prod.swap) hXZ
      rw [Measure.map_map measurable_swap (hX.prodMk hZ), Measure.prod_swap] at hswap
      exact hswap
    have hYZ : Measure.map (fun p => (Y p, Z p)) P = γ.prod γ := by
      let mp1 := (measurePreserving_prodAssoc γ γ γ).symm
      let mp2 := (Measure.measurePreserving_swap (μ := γ) (ν := γ)).prod (MeasurePreserving.id γ)
      let mp3 := measurePreserving_prodAssoc γ γ γ
      let mp := mp3.comp (mp2.comp mp1)
      have hcomm : (fun p : ℝ × ℝ × ℝ => (Y p, Z p)) =
          (fun p : ℝ × ℝ × ℝ => (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) ∘
            (MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘ MeasurableEquiv.prodAssoc.symm) := by
        ext p
        · rcases p with ⟨x, y, w⟩; rfl
        · rcases p with ⟨x, y, w⟩; simp [MeasurableEquiv.prodAssoc, Z, mul_comm]
      have hm_xz : Measurable (fun p : ℝ × ℝ × ℝ =>
          (p.1, (if 0 ≤ p.1 * p.2.1 then (1 : ℝ) else -1) * |p.2.2|)) := by
        refine measurable_fst.prodMk ?_
        exact (Measurable.ite (measurableSet_le measurable_const
          (measurable_fst.mul (measurable_fst.comp measurable_snd)))
          measurable_const measurable_const).mul
          (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))
      rw [hcomm, ← Measure.map_map hm_xz mp.measurable, mp.map_eq]
      exact pair_law_XZ
    refine ⟨ℝ × ℝ × ℝ, inferInstance, P, inferInstance, X, Y, Z, hX, hY, hZ, hXY, hYZ, hZX, ?_⟩
    have hXYZ : (fun p : ℝ × ℝ × ℝ => X p * Y p * Z p) =
        fun p => |p.1| * (|p.2.1| * |p.2.2|) := by
      ext p
      dsimp [X, Y, Z]
      by_cases h : 0 ≤ p.1 * p.2.1
      · simp only [h, ↓reduceIte, one_mul, mul_assoc]
        calc
          p.1 * (p.2.1 * |p.2.2|) = (p.1 * p.2.1) * |p.2.2| := by ring
          _ = |p.1 * p.2.1| * |p.2.2| := by rw [abs_of_nonneg h]
          _ = |p.1| * (|p.2.1| * |p.2.2|) := by rw [abs_mul, mul_assoc]
      · simp only [h, ↓reduceIte]
        have hlt : p.1 * p.2.1 < 0 := lt_of_not_ge h
        calc
          p.1 * p.2.1 * (-1 * |p.2.2|) = -(p.1 * p.2.1) * |p.2.2| := by ring
          _ = |p.1 * p.2.1| * |p.2.2| := by rw [abs_of_neg hlt]
          _ = |p.1| * (|p.2.1| * |p.2.2|) := by rw [abs_mul, mul_assoc]
    rw [hXYZ]
    dsimp only [P]
    rw [integral_prod_mul (f := fun x : ℝ => |x|) (g := fun q : ℝ × ℝ => |q.1| * |q.2|),
      integral_prod_mul (f := fun x : ℝ => |x|) (g := fun y : ℝ => |y|),
      integral_abs_gaussianReal]
    ring
