import OMAStatements.S_mo_362289

namespace Mo362289Proof

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal ContDiff

noncomputable section

private def betaPdf (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ else 0

private lemma betaPdf_nonneg (x : ℝ) : 0 ≤ betaPdf x := by
  unfold betaPdf
  split_ifs
  · positivity
  · exact le_rfl

private lemma measurable_betaPdf : Measurable betaPdf := by
  unfold betaPdf
  refine Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) ?_ measurable_const
  fun_prop

private def mu0 : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (betaPdf x))

private lemma sinSq_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
  ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by simp)

private lemma sinSq_strictMonoOn :
    StrictMonoOn (fun θ => Real.sin θ ^ 2) (Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by fun_prop)
    (fun θ _ => (sinSq_hasDerivAt θ).hasDerivWithinAt) ?_
  intro θ hθ
  rw [interior_Icc] at hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  positivity

private lemma sinSq_injOn : InjOn (fun θ => Real.sin θ ^ 2) (Ioo 0 (Real.pi / 2)) :=
  sinSq_strictMonoOn.injOn.mono Ioo_subset_Icc_self

private lemma sinSq_image_Ioo :
    (fun θ => Real.sin θ ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have h1 : Real.sin θ ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hc0]
    exact ⟨sq_pos_of_pos hs0, h1⟩
  · intro hy
    have hcont : ContinuousOn (fun θ => Real.sin θ ^ 2) (Icc 0 (Real.pi / 2)) := by fun_prop
    have hy' : y ∈ Ioo ((fun θ => Real.sin θ ^ 2) 0) ((fun θ => Real.sin θ ^ 2) (Real.pi / 2)) := by
      simpa using hy
    exact intermediate_value_Ioo (by linarith [Real.pi_pos]) hcont hy'

private lemma sinSq_betaPdf_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ENNReal.ofReal |2 * Real.sin θ * Real.cos θ| * ENNReal.ofReal (betaPdf (Real.sin θ ^ 2)) =
      ENNReal.ofReal (2 / Real.pi) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hy : Real.sin θ ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    rw [← sinSq_image_Ioo]
    exact mem_image_of_mem _ hθ
  have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt : Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) = Real.sin θ * Real.cos θ := by
    rw [h1, ← mul_pow, Real.sqrt_sq (mul_nonneg hs.le hc.le)]
  have hpos : 0 ≤ 2 * Real.sin θ * Real.cos θ := by positivity
  rw [abs_of_nonneg hpos, betaPdf, if_pos (mem_Ioo.mp hy), hsqrt, ← ENNReal.ofReal_mul hpos]
  congr 1
  field_simp [Real.pi_ne_zero, hs.ne', hc.ne']

private lemma lintegral_betaPdf_eq_one :
    ∫⁻ x, ENNReal.ofReal (betaPdf x) = 1 := by
  have hsupp : ∫⁻ x, ENNReal.ofReal (betaPdf x) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (betaPdf x) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, betaPdf, if_neg (fun h => hx (mem_Ioo.mpr h)), ENNReal.ofReal_zero]
  rw [hsupp, ← sinSq_image_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (sinSq_hasDerivAt θ).hasDerivWithinAt) sinSq_injOn]
  have hcongr : ∫⁻ θ in Ioo 0 (Real.pi / 2),
      ENNReal.ofReal |2 * Real.sin θ * Real.cos θ| * ENNReal.ofReal (betaPdf (Real.sin θ ^ 2)) =
      ∫⁻ _ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (2 / Real.pi) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun _ hθ => sinSq_betaPdf_mul hθ)
  rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [hpi, ENNReal.ofReal_one]

private instance mu0_isProbability : IsProbabilityMeasure mu0 where
  measure_univ := by
    rw [mu0, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_betaPdf_eq_one

private def w1 : ℝ := 3 / 5
private def w2 : ℝ := 2 / 5

private def q0Enn (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹)) * ENNReal.ofReal (betaPdf y)

private def q0 (u : ℝ) : ℝ := (q0Enn u).toReal

private lemma q0_nonneg (u : ℝ) : 0 ≤ q0 u := ENNReal.toReal_nonneg

private lemma measurable_q0Enn : Measurable q0Enn := by
  unfold q0Enn
  have hf : Measurable (fun xy : ℝ × ℝ =>
      ENNReal.ofReal (w1⁻¹ * betaPdf ((xy.1 - w2 * xy.2) * w1⁻¹)) *
        ENNReal.ofReal (betaPdf xy.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_betaPdf.comp ((measurable_fst.sub (measurable_const.mul measurable_snd)).mul_const w1⁻¹)))).mul
      (ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_snd))
  exact Measurable.lintegral_prod_right' hf

private lemma lintegral_scale_shift {y : ℝ} (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g (w1 * x + w2 * y) * ENNReal.ofReal (betaPdf x) =
      ∫⁻ u : ℝ, g u * ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹)) := by
  let L : ℝ → ℝ := fun x => w1 * x + w2 * y
  have hw1 : (0 : ℝ) < w1 := by norm_num [w1]
  have himg : L '' univ = univ := by
    ext u
    refine ⟨fun _ => trivial, fun _ => ⟨(u - w2 * y) * w1⁻¹, trivial, ?_⟩⟩
    dsimp [L]
    field_simp [hw1.ne']
    ring
  have hinj : InjOn L univ := fun x₁ _ x₂ _ h => by
    dsimp [L] at h
    nlinarith
  have hderiv : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt L w1 univ x := fun x _ => by
    have hd : HasDerivAt L w1 x := by
      simpa [L] using ((hasDerivAt_id x).const_mul w1).add_const (w2 * y)
    exact hd.hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj
    (fun u => g u * ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹)))
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
  refine Eq.trans ?_ hcov.symm
  refine lintegral_congr fun x => ?_
  have hx : (L x - w2 * y) * w1⁻¹ = x := by
    dsimp [L]
    field_simp [hw1.ne']
    ring
  rw [hx, abs_of_pos hw1, mul_left_comm, ← ENNReal.ofReal_mul hw1.le]
  have hww : w1 * w1⁻¹ = 1 := mul_inv_cancel₀ hw1.ne'
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hw1.le, ← mul_assoc, hww, one_mul]

private lemma nu_eq_withDensity_q0Enn :
    ((Measure.pi fun _ : Fin 2 => mu0).map (fun X => w1 * X 0 + w2 * X 1)) =
      volume.withDensity q0Enn := by
  have hpi : (Measure.pi fun _ : Fin 2 => mu0).map (fun X => w1 * X 0 + w2 * X 1) =
      (mu0.prod mu0).map (fun xy : ℝ × ℝ => w1 * xy.1 + w2 * xy.2) := by
    have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => mu0)
    rw [← hmp.map_eq, Measure.map_map]
    · rfl
    · fun_prop
    · exact hmp.measurable
  rw [hpi]
  refine Measure.ext fun s hs => ?_
  have hmeas_sum : Measurable (fun xy : ℝ × ℝ => w1 * xy.1 + w2 * xy.2) := by fun_prop
  rw [Measure.map_apply hmeas_sum hs, withDensity_apply q0Enn hs]
  rw [← lintegral_indicator_one (hmeas_sum hs)]
  have hprod : mu0.prod mu0 = (volume.prod volume).withDensity
      (fun xy : ℝ × ℝ => ENNReal.ofReal (betaPdf xy.1) * ENNReal.ofReal (betaPdf xy.2)) :=
    prod_withDensity (ENNReal.measurable_ofReal.comp measurable_betaPdf)
      (ENNReal.measurable_ofReal.comp measurable_betaPdf)
  rw [hprod, lintegral_withDensity_eq_lintegral_mul (volume.prod volume)
    (f := fun xy : ℝ × ℝ => ENNReal.ofReal (betaPdf xy.1) * ENNReal.ofReal (betaPdf xy.2))
    ((ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_snd)))
    (measurable_one.indicator (hmeas_sum hs))]
  rw [lintegral_prod_symm]
  · simp only [Pi.mul_apply]
    have h1 : (∫⁻ y : ℝ, ∫⁻ x : ℝ,
        (ENNReal.ofReal (betaPdf x) * ENNReal.ofReal (betaPdf y)) *
          ((fun xy : ℝ × ℝ => w1 * xy.1 + w2 * xy.2) ⁻¹' s).indicator 1 (x, y)) =
        ∫⁻ y : ℝ, ENNReal.ofReal (betaPdf y) *
          ∫⁻ u : ℝ, s.indicator 1 u * ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹)) := by
      refine lintegral_congr fun y => ?_
      have hinner : (∫⁻ x : ℝ, (ENNReal.ofReal (betaPdf x) * ENNReal.ofReal (betaPdf y)) *
          ((fun xy : ℝ × ℝ => w1 * xy.1 + w2 * xy.2) ⁻¹' s).indicator 1 (x, y)) =
          ENNReal.ofReal (betaPdf y) *
            ∫⁻ x : ℝ, s.indicator 1 (w1 * x + w2 * y) * ENNReal.ofReal (betaPdf x) := by
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun x => ?_
          have hind : ((fun xy : ℝ × ℝ => w1 * xy.1 + w2 * xy.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) =
              s.indicator (1 : ℝ → ℝ≥0∞) (w1 * x + w2 * y) := by
            by_cases hxy : w1 * x + w2 * y ∈ s <;> simp [hxy]
          rw [hind]
          ring
        · exact ((measurable_one.indicator hs).comp (by fun_prop)).mul
            (ENNReal.measurable_ofReal.comp measurable_betaPdf)
      rw [hinner, lintegral_scale_shift (s.indicator 1)]
    have h2 : (∫⁻ y : ℝ, ENNReal.ofReal (betaPdf y) *
          ∫⁻ u : ℝ, s.indicator 1 u * ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹))) =
        ∫⁻ y : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal (betaPdf y) *
          (s.indicator 1 u * ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹))) := by
      refine lintegral_congr fun y => ?_
      rw [← lintegral_const_mul]
      exact (measurable_one.indicator hs).mul (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_betaPdf.comp
          ((measurable_id.sub_const (w2 * y)).mul_const w1⁻¹))))
    rw [h1, h2, lintegral_lintegral_swap]
    · rw [← lintegral_indicator hs]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ s
      · simp only [indicator_of_mem hu, Pi.one_apply, one_mul, q0Enn]
        refine lintegral_congr fun y => ?_
        rw [mul_comm]
      · simp [indicator_of_notMem hu]
    · refine ((ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_fst)).mul ?_).aemeasurable
      exact ((measurable_one.indicator hs).comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (measurable_betaPdf.comp ((measurable_snd.sub (measurable_const.mul measurable_fst)).mul_const w1⁻¹))))
  · refine ((ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (measurable_betaPdf.comp measurable_snd))).mul ?_ |>.aemeasurable
    exact measurable_one.indicator (hmeas_sum hs)

private lemma nu_eq_withDensity_q0 :
    ((Measure.pi fun _ : Fin 2 => mu0).map (fun X => w1 * X 0 + w2 * X 1)) =
      volume.withDensity (fun u => ENNReal.ofReal (q0 u)) := by
  rw [nu_eq_withDensity_q0Enn]
  have htot : ∫⁻ u, q0Enn u = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply q0Enn MeasurableSet.univ, ← nu_eq_withDensity_q0Enn,
      Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  have hae : ∀ᵐ u, q0Enn u < (⊤ : ℝ≥0∞) := ae_lt_top measurable_q0Enn (by rw [htot]; simp)
  refine withDensity_congr_ae (hae.mono fun u hu => ?_)
  exact (ENNReal.ofReal_toReal hu.ne).symm

private def fFun (x θ : ℝ) : ℝ :=
  (x - w2 * Real.sin θ ^ 2) * (w1 - x + w2 * Real.sin θ ^ 2)

private def f1Fun (x θ : ℝ) : ℝ :=
  w1 - 2 * x + 2 * w2 * Real.sin θ ^ 2

private def g0 (x θ : ℝ) : ℝ :=
  (Real.sqrt (fFun x θ))⁻¹

private def g1 (x θ : ℝ) : ℝ :=
  -(1 / 2) * f1Fun x θ * (fFun x θ)⁻¹ * (Real.sqrt (fFun x θ))⁻¹

private def g2 (x θ : ℝ) : ℝ :=
  (fFun x θ)⁻¹ * (Real.sqrt (fFun x θ))⁻¹ +
    (3 / 4) * f1Fun x θ ^ 2 * (fFun x θ ^ 2)⁻¹ * (Real.sqrt (fFun x θ))⁻¹

private def qS (x : ℝ) : ℝ :=
  (2 / Real.pi ^ 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g0 x θ

private def qS1 (x : ℝ) : ℝ :=
  (2 / Real.pi ^ 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g1 x θ

private def qS2 (x : ℝ) : ℝ :=
  (2 / Real.pi ^ 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g2 x θ

private lemma fFun_bounds {x θ : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    1 / 400 ≤ fFun x θ ∧ fFun x θ ≤ 1 := by
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hw1 : w1 = 3 / 5 := rfl
  have hw2 : w2 = 2 / 5 := rfl
  have ha1 : 1 / 20 ≤ x - w2 * Real.sin θ ^ 2 := by rw [hw2]; linarith [hx.1]
  have ha2 : x - w2 * Real.sin θ ^ 2 ≤ 1 := by rw [hw2]; linarith [hx.2]
  have hb1 : 1 / 20 ≤ w1 - x + w2 * Real.sin θ ^ 2 := by rw [hw1, hw2]; linarith [hx.2]
  have hb2 : w1 - x + w2 * Real.sin θ ^ 2 ≤ 1 := by rw [hw1, hw2]; linarith [hx.1]
  constructor <;> unfold fFun <;> nlinarith

private lemma f1Fun_bound (x θ : ℝ) (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    |f1Fun x θ| ≤ 3 := by
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hw1 : w1 = 3 / 5 := rfl
  have hw2 : w2 = 2 / 5 := rfl
  rw [abs_le]
  unfold f1Fun
  rw [hw1, hw2]
  constructor <;> linarith [hx.1, hx.2]

private lemma g0_nonneg {x θ : ℝ} : 0 ≤ g0 x θ := by
  unfold g0
  positivity

private lemma g0_continuousOn {x : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    Continuous (fun θ => g0 x θ) := by
  unfold g0
  refine Continuous.inv₀ (Continuous.sqrt (by unfold fFun; fun_prop)) fun θ => ?_
  have hf := (fFun_bounds (θ := θ) hx).1
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hf)).ne'

private lemma q0_eq_qS {u : ℝ} (hu : u ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    q0 u = qS u := by
  have hsupp : q0Enn u = ∫⁻ y in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * y) * w1⁻¹) * betaPdf y) := by
    unfold q0Enn
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num [w1]) (betaPdf_nonneg _))]
    · have hy0 : betaPdf y = 0 := by rw [betaPdf, if_neg (fun h => hy (mem_Ioo.mpr h))]
      rw [indicator_of_notMem hy, hy0, ENNReal.ofReal_zero, mul_zero]
  rw [q0, hsupp, ← sinSq_image_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (sinSq_hasDerivAt θ).hasDerivWithinAt) sinSq_injOn]
  have hcongr : ∫⁻ θ in Ioo 0 (Real.pi / 2),
      ENNReal.ofReal |2 * Real.sin θ * Real.cos θ| *
        ENNReal.ofReal (w1⁻¹ * betaPdf ((u - w2 * Real.sin θ ^ 2) * w1⁻¹) * betaPdf (Real.sin θ ^ 2)) =
      ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal ((2 / Real.pi ^ 2) * g0 u θ) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hy : Real.sin θ ^ 2 ∈ Ioo (0 : ℝ) 1 := by
      rw [← sinSq_image_Ioo]
      exact mem_image_of_mem _ hθ
    have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hw1_val : w1 = 3 / 5 := rfl
    have hw2_val : w2 = 2 / 5 := rfl
    have hu1 : (u - w2 * Real.sin θ ^ 2) * w1⁻¹ ∈ Ioo (0 : ℝ) 1 := by
      rw [hw1_val, hw2_val]
      constructor <;> linarith [hu.1, hu.2]
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt_y : Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) = Real.sin θ * Real.cos θ := by
      rw [h1, ← mul_pow, Real.sqrt_sq (mul_nonneg hs.le hc.le)]
    have hxy_alg : (u - w2 * Real.sin θ ^ 2) * w1⁻¹ * (1 - (u - w2 * Real.sin θ ^ 2) * w1⁻¹) =
        fFun u θ * (w1⁻¹) ^ 2 := by
      unfold fFun
      have hw1 : w1 ≠ 0 := by norm_num [w1]
      field_simp [hw1]
      ring
    have hfpos : 0 ≤ fFun u θ := by linarith [(fFun_bounds (θ := θ) hu).1]
    have hsqrt_x : Real.sqrt ((u - w2 * Real.sin θ ^ 2) * w1⁻¹ * (1 - (u - w2 * Real.sin θ ^ 2) * w1⁻¹)) =
        Real.sqrt (fFun u θ) * w1⁻¹ := by
      rw [hxy_alg, Real.sqrt_mul hfpos, Real.sqrt_sq (by norm_num [w1])]
    have hpos_d : 0 ≤ 2 * Real.sin θ * Real.cos θ := by positivity
    rw [abs_of_nonneg hpos_d, ← ENNReal.ofReal_mul hpos_d]
    congr 1
    have hby : betaPdf (Real.sin θ ^ 2) =
        (Real.pi * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)))⁻¹ := by
      rw [betaPdf, if_pos (mem_Ioo.mp hy)]
    have hbx : betaPdf ((u - w2 * Real.sin θ ^ 2) * w1⁻¹) =
        (Real.pi * Real.sqrt ((u - w2 * Real.sin θ ^ 2) * w1⁻¹ *
          (1 - (u - w2 * Real.sin θ ^ 2) * w1⁻¹)))⁻¹ := by
      rw [betaPdf, if_pos (mem_Ioo.mp hu1)]
    rw [hby, hbx, hsqrt_y, hsqrt_x]
    unfold g0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hw1 : w1 ≠ 0 := by norm_num [w1]
    have hsqf : Real.sqrt (fFun u θ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [(fFun_bounds (θ := θ) hu).1])).ne'
    field_simp [hpi, hw1, hs.ne', hc.ne', hsqf]
  rw [hcongr]
  have hint : IntegrableOn (fun θ => (2 / Real.pi ^ 2) * g0 u θ) (Ioo 0 (Real.pi / 2)) :=
    ((continuous_const.mul (g0_continuousOn hu)).continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 (Real.pi / 2))] fun θ => (2 / Real.pi ^ 2) * g0 u θ :=
    ae_of_all _ fun θ => mul_nonneg (by positivity) g0_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity), qS,
      ← intervalIntegral.integral_const_mul]
  · exact setIntegral_nonneg measurableSet_Ioo fun θ _ => mul_nonneg (by positivity) g0_nonneg

private lemma hasDerivAt_fFun (x θ : ℝ) :
    HasDerivAt (fun t => fFun t θ) (f1Fun x θ) x := by
  unfold fFun
  have ha : HasDerivAt (fun t => t - w2 * Real.sin θ ^ 2) 1 x :=
    (hasDerivAt_id x).sub_const (w2 * Real.sin θ ^ 2)
  have hb : HasDerivAt (fun t => w1 - t + w2 * Real.sin θ ^ 2) (-1) x := by
    refine (((hasDerivAt_const x w1).sub (hasDerivAt_id x)).add_const (w2 * Real.sin θ ^ 2)).congr_deriv ?_
    ring
  refine (ha.mul hb).congr_deriv ?_
  unfold f1Fun
  ring

private lemma hasDerivAt_f1Fun (x θ : ℝ) :
    HasDerivAt (fun t => f1Fun t θ) (-2) x := by
  unfold f1Fun
  refine (((hasDerivAt_const x w1).sub ((hasDerivAt_id x).const_mul 2)).add_const
    (2 * w2 * Real.sin θ ^ 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_g0 {x θ : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    HasDerivAt (fun t => g0 t θ) (g1 x θ) x := by
  have hfpos : 0 < fFun x θ := lt_of_lt_of_le (by norm_num) (fFun_bounds (θ := θ) hx).1
  have hsq : HasDerivAt (fun t => Real.sqrt (fFun t θ))
      (f1Fun x θ / (2 * Real.sqrt (fFun x θ))) x :=
    (hasDerivAt_fFun x θ).sqrt hfpos.ne'
  have hinv := hsq.inv (Real.sqrt_pos.mpr hfpos).ne'
  refine hinv.congr_deriv ?_
  unfold g1
  have hsq2 : Real.sqrt (fFun x θ) ^ 2 = fFun x θ := Real.sq_sqrt hfpos.le
  have hfne : fFun x θ ≠ 0 := hfpos.ne'
  have hsqne : Real.sqrt (fFun x θ) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
  field_simp [hfne, hsqne]
  rw [hsq2]

private lemma hasDerivAt_g1 {x θ : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    HasDerivAt (fun t => g1 t θ) (g2 x θ) x := by
  have hfpos : 0 < fFun x θ := lt_of_lt_of_le (by norm_num) (fFun_bounds (θ := θ) hx).1
  have hfne : fFun x θ ≠ 0 := hfpos.ne'
  have hsqne : Real.sqrt (fFun x θ) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
  have hinvf : HasDerivAt (fun t => (fFun t θ)⁻¹) (-(f1Fun x θ) / fFun x θ ^ 2) x :=
    (hasDerivAt_fFun x θ).inv hfne
  have hinvsq : HasDerivAt (fun t => (Real.sqrt (fFun t θ))⁻¹) (g1 x θ) x :=
    hasDerivAt_g0 hx
  have hprod : HasDerivAt (fun t => f1Fun t θ * (fFun t θ)⁻¹)
      ((-2) * (fFun x θ)⁻¹ + f1Fun x θ * (-(f1Fun x θ) / fFun x θ ^ 2)) x :=
    (hasDerivAt_f1Fun x θ).mul hinvf
  have hfull := ((hprod.const_mul (-(1 / 2 : ℝ))).mul hinvsq)
  have heq : (fun t => g1 t θ) =
      (fun t => (-(1 / 2 : ℝ) * (f1Fun t θ * (fFun t θ)⁻¹)) * (Real.sqrt (fFun t θ))⁻¹) := by
    ext t
    unfold g1
    ring
  rw [heq]
  refine hfull.congr_deriv ?_
  unfold g1 g2
  field_simp [hfne, hsqne]
  ring

private lemma g1_bound {x θ : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    ‖g1 x θ‖ ≤ 12000 := by
  have hf := (fFun_bounds (θ := θ) hx).1
  have hf1 := f1Fun_bound x θ hx
  have hsq : 1 / 20 ≤ Real.sqrt (fFun x θ) := by
    have : (1 / 20 : ℝ) = Real.sqrt (1 / 400) := by norm_num
    rw [this]
    exact Real.sqrt_le_sqrt hf
  have hi1 : (fFun x θ)⁻¹ ≤ 400 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hi2 : (Real.sqrt (fFun x θ))⁻¹ ≤ 20 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have ha : |f1Fun x θ| * (fFun x θ)⁻¹ ≤ 3 * 400 :=
    mul_le_mul hf1 hi1 (by positivity) (by norm_num)
  have hb : (1 / 2 : ℝ) * (|f1Fun x θ| * (fFun x θ)⁻¹) * (Real.sqrt (fFun x θ))⁻¹ ≤
      (1 / 2) * (3 * 400) * 20 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hi2 (by positivity) (by norm_num)
  rw [Real.norm_eq_abs, g1, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv,
    show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
    abs_of_pos (lt_of_lt_of_le (by norm_num) hf),
    abs_of_pos (lt_of_lt_of_le (by norm_num) hsq)]
  linarith

private lemma g2_bound {x θ : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    ‖g2 x θ‖ ≤ 10 ^ 8 := by
  have hf := (fFun_bounds (θ := θ) hx).1
  have hf1 := f1Fun_bound x θ hx
  have hsq : 1 / 20 ≤ Real.sqrt (fFun x θ) := by
    have : (1 / 20 : ℝ) = Real.sqrt (1 / 400) := by norm_num
    rw [this]
    exact Real.sqrt_le_sqrt hf
  have hi1 : (fFun x θ)⁻¹ ≤ 400 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hi1' : 0 ≤ (fFun x θ)⁻¹ := by positivity
  have hi2 : (Real.sqrt (fFun x θ))⁻¹ ≤ 20 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hi2' : 0 ≤ (Real.sqrt (fFun x θ))⁻¹ := by positivity
  have hi3 : (fFun x θ ^ 2)⁻¹ ≤ 160000 := by
    rw [← inv_pow]
    nlinarith
  have hi3' : 0 ≤ (fFun x θ ^ 2)⁻¹ := by positivity
  have hf1sq : f1Fun x θ ^ 2 ≤ 9 := by
    rw [← sq_abs (f1Fun x θ)]
    nlinarith [abs_nonneg (f1Fun x θ)]
  have ha : (fFun x θ)⁻¹ * (Real.sqrt (fFun x θ))⁻¹ ≤ 400 * 20 := by nlinarith
  have hb : f1Fun x θ ^ 2 * (fFun x θ ^ 2)⁻¹ ≤ 9 * 160000 := by
    nlinarith [sq_nonneg (f1Fun x θ)]
  have hc : f1Fun x θ ^ 2 * (fFun x θ ^ 2)⁻¹ * (Real.sqrt (fFun x θ))⁻¹ ≤ 9 * 160000 * 20 := by
    nlinarith [mul_nonneg (sq_nonneg (f1Fun x θ)) hi3']
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · unfold g2
    linarith
  · unfold g2
    positivity

private lemma continuous_g1 {x : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    Continuous (g1 x) := by
  have hfpos : ∀ θ : ℝ, 0 < fFun x θ := fun θ => lt_of_lt_of_le (by norm_num) (fFun_bounds hx).1
  have hne : ∀ θ : ℝ, fFun x θ ≠ 0 := fun θ => (hfpos θ).ne'
  have hsqne : ∀ θ : ℝ, Real.sqrt (fFun x θ) ≠ 0 := fun θ => (Real.sqrt_pos.mpr (hfpos θ)).ne'
  have hcf : Continuous (fun θ => fFun x θ) := by unfold fFun; fun_prop
  have hcf1 : Continuous (fun θ => f1Fun x θ) := by unfold f1Fun; fun_prop
  unfold g1
  exact ((continuous_const.mul hcf1).mul (hcf.inv₀ hne)).mul (hcf.sqrt.inv₀ hsqne)

private lemma hasDerivAt_qS {x : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    HasDerivAt qS (qS1 x) x := by
  have hs : Ioo (9 / 20 : ℝ) (11 / 20) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (g0 y) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    (isOpen_Ioo.eventually_mem hx).mono fun y hy => (g0_continuousOn hy).aestronglyMeasurable
  have hint0 : IntervalIntegrable (g0 x) volume 0 (Real.pi / 2) :=
    (g0_continuousOn hx).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (g1 x) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    (continuous_g1 hx).aestronglyMeasurable
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint0 hmeas'
    (ae_of_all _ fun θ _ y hy => g1_bound hy) intervalIntegrable_const
    (ae_of_all _ fun θ _ y hy => hasDerivAt_g0 hy)
  exact hd.2.const_mul (2 / Real.pi ^ 2)

private lemma continuous_g2 {x : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    Continuous (g2 x) := by
  have hfpos : ∀ θ : ℝ, 0 < fFun x θ := fun θ => lt_of_lt_of_le (by norm_num) (fFun_bounds hx).1
  have hne : ∀ θ : ℝ, fFun x θ ≠ 0 := fun θ => (hfpos θ).ne'
  have hsqne : ∀ θ : ℝ, Real.sqrt (fFun x θ) ≠ 0 := fun θ => (Real.sqrt_pos.mpr (hfpos θ)).ne'
  have hcf : Continuous (fun θ => fFun x θ) := by unfold fFun; fun_prop
  have hcf1 : Continuous (fun θ => f1Fun x θ) := by unfold f1Fun; fun_prop
  unfold g2
  exact (hcf.inv₀ hne).mul (hcf.sqrt.inv₀ hsqne) |>.add
    (((continuous_const.mul (hcf1.pow 2)).mul ((hcf.pow 2).inv₀ fun θ => pow_ne_zero 2 (hne θ))).mul
      (hcf.sqrt.inv₀ hsqne))

private lemma hasDerivAt_qS1 {x : ℝ} (hx : x ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    HasDerivAt qS1 (qS2 x) x := by
  have hs : Ioo (9 / 20 : ℝ) (11 / 20) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (g1 y) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    (isOpen_Ioo.eventually_mem hx).mono fun y hy => (continuous_g1 hy).aestronglyMeasurable
  have hint0 : IntervalIntegrable (g1 x) volume 0 (Real.pi / 2) :=
    (continuous_g1 hx).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (g2 x) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    (continuous_g2 hx).aestronglyMeasurable
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint0 hmeas'
    (ae_of_all _ fun θ _ y hy => g2_bound hy) intervalIntegrable_const
    (ae_of_all _ fun θ _ y hy => hasDerivAt_g1 hy)
  exact hd.2.const_mul (2 / Real.pi ^ 2)

private lemma continuousOn_qS2 : ContinuousOn qS2 (Ioo (9 / 20 : ℝ) (11 / 20)) := by
  unfold qS2
  refine continuousOn_const.mul ?_
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi]
  refine continuousOn_of_dominated (μ := volume.restrict (Ioc 0 (Real.pi / 2)))
    (bound := fun _ => (10 : ℝ) ^ 8) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro x hx
    exact (continuous_g2 hx).aestronglyMeasurable
  · intro x hx
    exact ae_of_all _ fun θ => g2_bound hx
  · refine ae_of_all _ fun θ => ?_
    intro x hx
    have hfpos : 0 < fFun x θ := lt_of_lt_of_le (by norm_num) (fFun_bounds hx).1
    have hne : fFun x θ ≠ 0 := hfpos.ne'
    have hsqne : Real.sqrt (fFun x θ) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
    have hcf : ContinuousAt (fun t => fFun t θ) x := by unfold fFun; fun_prop
    have hcf1 : ContinuousAt (fun t => f1Fun t θ) x := by unfold f1Fun; fun_prop
    refine ContinuousAt.continuousWithinAt ?_
    unfold g2
    exact (hcf.inv₀ hne).mul (hcf.sqrt.inv₀ hsqne) |>.add
      (((continuousAt_const.mul (hcf1.pow 2)).mul ((hcf.pow 2).inv₀ (pow_ne_zero 2 hne))).mul
        (hcf.sqrt.inv₀ hsqne))

private lemma contDiffAt_qS : ContDiffAt ℝ 2 qS (1 / 2) := by
  let U : Set ℝ := Ioo (9 / 20 : ℝ) (11 / 20)
  have hU : IsOpen U := isOpen_Ioo
  have h12 : (1 / 2 : ℝ) ∈ U := by norm_num [U]
  have hd1 : ContDiffOn ℝ 1 qS1 U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (hasDerivAt_qS1 hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    exact contDiffOn_zero.mpr (continuousOn_qS2.congr fun x hx => (hasDerivAt_qS1 hx).deriv)
  have hd2 : ContDiffOn ℝ 2 qS U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (hasDerivAt_qS hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    exact hd1.congr fun x hx => (hasDerivAt_qS hx).deriv
  exact hd2.contDiffAt (hU.mem_nhds h12)

private lemma qS_half_pos : 0 < qS (1 / 2) := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
  have hge : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), (1 : ℝ) ≤ g0 (1 / 2) θ := fun θ _ => by
    unfold g0
    have hf : fFun (1 / 2) θ ≤ 1 := (fFun_bounds (θ := θ) h12).2
    have hfp : 0 < fFun (1 / 2) θ := lt_of_lt_of_le (by norm_num) (fFun_bounds (θ := θ) h12).1
    have hsq : Real.sqrt (fFun (1 / 2) θ) ≤ 1 := Real.sqrt_le_one.mpr hf
    exact one_le_inv₀ (Real.sqrt_pos.mpr hfp) |>.mpr hsq
  have hint := intervalIntegral.integral_mono_on (by positivity) (intervalIntegrable_const (μ := volume))
    ((g0_continuousOn h12).intervalIntegrable _ _) hge
  unfold qS
  have hpi : 0 < Real.pi / 2 := by positivity
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint
  exact mul_pos (by positivity) (lt_of_lt_of_le hpi hint)

private lemma qS1_half_zero : qS1 (1 / 2) = 0 := by
  have hsymm : ∀ θ : ℝ, g1 (1 / 2) (Real.pi / 2 - θ) = -g1 (1 / 2) θ := fun θ => by
    have hsin : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
    have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hf : fFun (1 / 2) (Real.pi / 2 - θ) = fFun (1 / 2) θ := by
      unfold fFun
      rw [hsin, hsc]
      norm_num [w1, w2]
      ring
    have hf1 : f1Fun (1 / 2) (Real.pi / 2 - θ) = -f1Fun (1 / 2) θ := by
      unfold f1Fun
      rw [hsin, hsc]
      norm_num [w1, w2]
      ring
    unfold g1
    rw [hf, hf1]
    ring
  have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) θ =
      -∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) θ := by
    calc ∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) θ
        = ∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) (Real.pi / 2 - θ) := by
          rw [intervalIntegral.integral_comp_sub_left _ (Real.pi / 2), sub_self, sub_zero]
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), -g1 (1 / 2) θ := by
          refine intervalIntegral.integral_congr fun θ _ => hsymm θ
      _ = -∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) θ := intervalIntegral.integral_neg
  have hz : ∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (1 / 2) θ = 0 := by linarith
  unfold qS1
  rw [hz, mul_zero]

private lemma qS2_half_gt : 4 * qS (1 / 2) < qS2 (1 / 2) := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
  have hpoint : ∀ θ : ℝ, (100 / 9 : ℝ) * g0 (1 / 2) θ ≤ g2 (1 / 2) θ := fun θ => by
    have h4 : 4 * fFun (1 / 2) θ ≤ w1 ^ 2 := by
      unfold fFun
      nlinarith [sq_nonneg ((1 / 2 - w2 * Real.sin θ ^ 2) - (w1 - 1 / 2 + w2 * Real.sin θ ^ 2))]
    have hfpos : 0 < fFun (1 / 2) θ := lt_of_lt_of_le (by norm_num) (fFun_bounds (θ := θ) h12).1
    have hinv : (100 / 9 : ℝ) ≤ (fFun (1 / 2) θ)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hfpos]
      norm_num [w1] at h4 ⊢
      linarith
    have hterm1 : (100 / 9 : ℝ) * (Real.sqrt (fFun (1 / 2) θ))⁻¹ ≤
        (fFun (1 / 2) θ)⁻¹ * (Real.sqrt (fFun (1 / 2) θ))⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    have hterm2 : 0 ≤ (3 / 4 : ℝ) * f1Fun (1 / 2) θ ^ 2 * (fFun (1 / 2) θ ^ 2)⁻¹ *
        (Real.sqrt (fFun (1 / 2) θ))⁻¹ := by positivity
    unfold g2 g0
    linarith
  have hint_g0 : IntervalIntegrable (g0 (1 / 2)) volume 0 (Real.pi / 2) :=
    (g0_continuousOn h12).intervalIntegrable _ _
  have hint_g2 : IntervalIntegrable (g2 (1 / 2)) volume 0 (Real.pi / 2) :=
    (continuous_g2 h12).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by positivity) (hint_g0.const_mul (100 / 9))
    hint_g2 (fun θ _ => hpoint θ)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hq : (100 / 9 : ℝ) * qS (1 / 2) ≤ qS2 (1 / 2) := by
    unfold qS qS2
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  linarith [qS_half_pos]

private lemma qS_log_second_deriv :
    deriv (deriv (fun x => Real.log (qS x))) (1 / 2) = qS2 (1 / 2) / qS (1 / 2) := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
  have hq_pos : 0 < qS (1 / 2) := qS_half_pos
  have hq_cont : ContinuousAt qS (1 / 2) := (hasDerivAt_qS h12).continuousAt
  have hnhds : ∀ᶠ x in 𝓝 (1 / 2 : ℝ), x ∈ Ioo (9 / 20 : ℝ) (11 / 20) ∧ qS x ≠ 0 :=
    (isOpen_Ioo.eventually_mem h12).and (hq_cont.eventually_ne hq_pos.ne')
  have hderiv_ev : ∀ᶠ x in 𝓝 (1 / 2 : ℝ),
      deriv (fun t => Real.log (qS t)) x = qS1 x / qS x :=
    hnhds.mono fun x ⟨hx, hne⟩ => ((hasDerivAt_qS hx).log hne).deriv
  rw [EventuallyEq.deriv_eq hderiv_ev]
  have hd : HasDerivAt (fun x => qS1 x / qS x)
      ((qS2 (1 / 2) * qS (1 / 2) - qS1 (1 / 2) * qS1 (1 / 2)) / qS (1 / 2) ^ 2) (1 / 2) :=
    (hasDerivAt_qS1 h12).div (hasDerivAt_qS h12) hq_pos.ne'
  rw [hd.deriv, qS1_half_zero]
  field_simp [hq_pos.ne']
  ring

private lemma p1_log_second_deriv {q : ℝ → ℝ} (hq_eq : q =ᶠ[𝓝 (1 / 2)] qS) :
    deriv (deriv (fun φ => Real.log (q (Real.sin φ ^ 2) * Real.sin φ * Real.cos φ)))
      (Real.pi / 4) =
    deriv (deriv (fun x => Real.log (q x))) (1 / 2) - 4 := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
  have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [hs4, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_pos : 0 < Real.sin (Real.pi / 4) := by rw [hs4]; positivity
  have hc_pos : 0 < Real.cos (Real.pi / 4) := by rw [hc4]; positivity
  have hcont_sin : Continuous (fun φ : ℝ => Real.sin φ ^ 2) := by fun_prop
  have hq_pos : 0 < qS (1 / 2) := qS_half_pos
  have hev_comp : ∀ᶠ φ in 𝓝 (Real.pi / 4),
      q (Real.sin φ ^ 2) = qS (Real.sin φ ^ 2) ∧
      Real.sin φ ^ 2 ∈ Ioo (9 / 20 : ℝ) (11 / 20) ∧
      0 < Real.sin φ ∧ 0 < Real.cos φ ∧ 0 < qS (Real.sin φ ^ 2) :=
    (hcont_sin.continuousAt.tendsto.eventually (by rw [hsq4]; exact hq_eq)).and
      ((hcont_sin.continuousAt.tendsto.eventually (by rw [hsq4]; exact isOpen_Ioo.eventually_mem h12)).and
        ((continuousAt_const.eventually_lt Real.continuous_sin.continuousAt hs_pos).and
          ((continuousAt_const.eventually_lt Real.continuous_cos.continuousAt hc_pos).and
            (hcont_sin.continuousAt.tendsto.eventually (by
              rw [hsq4]
              exact continuousAt_const.eventually_lt (hasDerivAt_qS h12).continuousAt hq_pos)))))
  have hlog_eq : (fun φ => Real.log (q (Real.sin φ ^ 2) * Real.sin φ * Real.cos φ)) =ᶠ[𝓝 (Real.pi / 4)]
      (fun φ => Real.log (qS (Real.sin φ ^ 2)) + Real.log (Real.sin φ) + Real.log (Real.cos φ)) := by
    refine hev_comp.mono fun φ ⟨hqφ, _, hsφ, hcφ, hqSφ⟩ => ?_
    dsimp only
    rw [hqφ, Real.log_mul (mul_pos hqSφ hsφ).ne' hcφ.ne', Real.log_mul hqSφ.ne' hsφ.ne']
  have hderiv1 : (fun φ => deriv (fun t => Real.log (q (Real.sin t ^ 2) * Real.sin t * Real.cos t)) φ)
      =ᶠ[𝓝 (Real.pi / 4)]
      (fun φ => (qS1 (Real.sin φ ^ 2) / qS (Real.sin φ ^ 2)) * (2 * Real.sin φ * Real.cos φ) +
        Real.cos φ / Real.sin φ + (-Real.sin φ) / Real.cos φ) := by
    have hlog_d := hlog_eq.deriv
    refine (hlog_d.and hev_comp).mono fun φ ⟨hde, _, hx, hsφ, hcφ, hqSφ⟩ => ?_
    dsimp only
    rw [hde]
    have hd1 : HasDerivAt (fun t => Real.log (qS (Real.sin t ^ 2)))
        ((qS1 (Real.sin φ ^ 2) / qS (Real.sin φ ^ 2)) * (2 * Real.sin φ * Real.cos φ)) φ := by
      have hne_comp : (qS ∘ fun t => Real.sin t ^ 2) φ ≠ 0 := hqSφ.ne'
      refine (((hasDerivAt_qS hx).comp φ (sinSq_hasDerivAt φ)).log hne_comp).congr_deriv ?_
      change qS1 (Real.sin φ ^ 2) * (2 * Real.sin φ * Real.cos φ) / qS (Real.sin φ ^ 2) =
        qS1 (Real.sin φ ^ 2) / qS (Real.sin φ ^ 2) * (2 * Real.sin φ * Real.cos φ)
      ring
    have hd2 : HasDerivAt (fun t => Real.log (Real.sin t)) (Real.cos φ / Real.sin φ) φ :=
      (Real.hasDerivAt_sin φ).log hsφ.ne'
    have hd3 : HasDerivAt (fun t => Real.log (Real.cos t)) ((-Real.sin φ) / Real.cos φ) φ :=
      (Real.hasDerivAt_cos φ).log hcφ.ne'
    exact ((hd1.add hd2).add hd3).deriv
  have hdd : deriv (deriv (fun x => Real.log (q x))) (1 / 2) = qS2 (1 / 2) / qS (1 / 2) :=
    (Filter.EventuallyEq.deriv_eq (hq_eq.fun_comp Real.log).deriv).trans qS_log_second_deriv
  rw [EventuallyEq.deriv_eq hderiv1, hdd]
  have hd_ratio : HasDerivAt (fun x => qS1 x / qS x) (qS2 (1 / 2) / qS (1 / 2))
      (Real.sin (Real.pi / 4) ^ 2) := by
    rw [hsq4]
    have hd := (hasDerivAt_qS1 h12).div (hasDerivAt_qS h12) hq_pos.ne'
    rw [qS1_half_zero] at hd
    refine hd.congr_deriv ?_
    field_simp [hq_pos.ne']
    ring
  have hd_u : HasDerivAt (fun t => Real.sin t ^ 2) 1 (Real.pi / 4) := by
    refine (sinSq_hasDerivAt (Real.pi / 4)).congr_deriv ?_
    rw [hs4, hc4]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hd_up : HasDerivAt (fun t => 2 * Real.sin t * Real.cos t) 0 (Real.pi / 4) := by
    refine (((Real.hasDerivAt_sin (Real.pi / 4)).const_mul 2).mul
      (Real.hasDerivAt_cos (Real.pi / 4))).congr_deriv ?_
    rw [hs4, hc4]
    ring
  have hd_term1 : HasDerivAt (fun t => (qS1 (Real.sin t ^ 2) / qS (Real.sin t ^ 2)) * (2 * Real.sin t * Real.cos t))
      (qS2 (1 / 2) / qS (1 / 2)) (Real.pi / 4) := by
    refine ((hd_ratio.comp (Real.pi / 4) hd_u).mul hd_up).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hsq4, hs4, hc4]
    simp only [qS1_half_zero, zero_div, zero_mul, add_zero]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hd_term2 : HasDerivAt (fun t => Real.cos t / Real.sin t) (-2) (Real.pi / 4) := by
    refine ((Real.hasDerivAt_cos (Real.pi / 4)).div (Real.hasDerivAt_sin (Real.pi / 4))
      hs_pos.ne').congr_deriv ?_
    change (-Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) -
      Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4)) / Real.sin (Real.pi / 4) ^ 2 = -2
    rw [hs4, hc4]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hd_term3 : HasDerivAt (fun t => (-Real.sin t) / Real.cos t) (-2) (Real.pi / 4) := by
    refine (((Real.hasDerivAt_sin (Real.pi / 4)).neg).div (Real.hasDerivAt_cos (Real.pi / 4))
      hc_pos.ne').congr_deriv ?_
    change (-Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) -
      (-Real.sin (Real.pi / 4)) * (-Real.sin (Real.pi / 4))) / Real.cos (Real.pi / 4) ^ 2 = -2
    rw [hs4, hc4]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum_d : HasDerivAt (fun φ =>
      (qS1 (Real.sin φ ^ 2) / qS (Real.sin φ ^ 2)) * (2 * Real.sin φ * Real.cos φ) +
        Real.cos φ / Real.sin φ + (-Real.sin φ) / Real.cos φ)
      (qS2 (1 / 2) / qS (1 / 2) - 4) (Real.pi / 4) :=
    ((hd_term1.add hd_term2).add hd_term3).congr_deriv (by ring)
  rw [hsum_d.deriv]

end

end Mo362289Proof

theorem OMA.solution : type_of% @OMA.S_mo_362289.main := by
  dsimp only
  refine ⟨2, ![Mo362289Proof.w1, Mo362289Proof.w2], by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Mo362289Proof.w1, Mo362289Proof.w2]
  · simp [Fin.sum_univ_two, Mo362289Proof.w1, Mo362289Proof.w2]
    norm_num
  · have hsum_eq : (fun X : Fin 2 → ℝ => ∑ i, ![Mo362289Proof.w1, Mo362289Proof.w2] i * X i) =
        (fun X : Fin 2 → ℝ => Mo362289Proof.w1 * X 0 + Mo362289Proof.w2 * X 1) := by
      ext X
      simp [Fin.sum_univ_two]
    have hnu : (MeasureTheory.Measure.pi fun _ : Fin 2 =>
          MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal
            (if 0 < x ∧ x < 1 then (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ else 0))).map
          (fun X => ∑ i, ![Mo362289Proof.w1, Mo362289Proof.w2] i * X i) =
        MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (Mo362289Proof.q0 x)) := by
      rw [hsum_eq]
      exact Mo362289Proof.nu_eq_withDensity_q0
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
    have hq0_eq : Mo362289Proof.q0 =ᶠ[nhds (1 / 2)] Mo362289Proof.qS :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h12) fun x hx => Mo362289Proof.q0_eq_qS hx
    refine ⟨Mo362289Proof.q0, Mo362289Proof.q0_nonneg, hnu,
      Mo362289Proof.contDiffAt_qS.congr_of_eventuallyEq hq0_eq, ?_⟩
    rw [Mo362289Proof.q0_eq_qS h12]
    exact Mo362289Proof.qS_half_pos
  · intro q hq_nn hq_dens hq_cd
    have hsum_eq : (fun X : Fin 2 → ℝ => ∑ i, ![Mo362289Proof.w1, Mo362289Proof.w2] i * X i) =
        (fun X : Fin 2 → ℝ => Mo362289Proof.w1 * X 0 + Mo362289Proof.w2 * X 1) := by
      ext X
      simp [Fin.sum_univ_two]
    have hnu : MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (q x)) =
        MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (Mo362289Proof.q0 x)) := by
      rw [← hq_dens, hsum_eq]
      exact Mo362289Proof.nu_eq_withDensity_q0
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (9 / 20 : ℝ) (11 / 20) := by norm_num
    have hcont_q : ∀ᶠ x in nhds (1 / 2 : ℝ), ContinuousAt q x :=
      (hq_cd.eventually (by decide)).mono fun _ h => h.continuousAt
    have hcont_qS : ∀ᶠ x in nhds (1 / 2 : ℝ), ContinuousAt Mo362289Proof.qS x :=
      (Mo362289Proof.contDiffAt_qS.eventually (by decide)).mono fun _ h => h.continuousAt
    have hU : ∃ δ : ℝ, 0 < δ ∧
        (∀ x ∈ Metric.ball (1 / 2 : ℝ) δ, x ∈ Set.Ioo (9 / 20 : ℝ) (11 / 20)) ∧
        ContinuousOn q (Metric.ball (1 / 2 : ℝ) δ) ∧
        ContinuousOn Mo362289Proof.qS (Metric.ball (1 / 2 : ℝ) δ) := by
      have hall := (isOpen_Ioo.eventually_mem h12).and (hcont_q.and hcont_qS)
      rcases Metric.mem_nhds_iff.mp hall with ⟨δ, hδ, hsub⟩
      refine ⟨δ, hδ, fun x hx => (hsub hx).1,
        fun x hx => (hsub hx).2.1.continuousWithinAt,
        fun x hx => (hsub hx).2.2.continuousWithinAt⟩
    rcases hU with ⟨δ, hδ, hIoo, hc_q, hc_qS⟩
    let B : Set ℝ := Metric.ball (1 / 2 : ℝ) δ
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hrest : (MeasureTheory.volume.restrict B).withDensity (fun x => ENNReal.ofReal (q x)) =
        (MeasureTheory.volume.restrict B).withDensity (fun x => ENNReal.ofReal (Mo362289Proof.q0 x)) := by
      rw [← MeasureTheory.restrict_withDensity hB_meas, ← MeasureTheory.restrict_withDensity hB_meas, hnu]
    have hm_q : AEMeasurable (fun x => ENNReal.ofReal (q x)) (MeasureTheory.volume.restrict B) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hc_q).aemeasurable hB_meas
    have hq0_on : Set.EqOn Mo362289Proof.q0 Mo362289Proof.qS B :=
      fun x hx => Mo362289Proof.q0_eq_qS (hIoo x hx)
    have hm_q0 : AEMeasurable (fun x => ENNReal.ofReal (Mo362289Proof.q0 x))
        (MeasureTheory.volume.restrict B) := by
      refine AEMeasurable.congr ((ENNReal.continuous_ofReal.comp_continuousOn hc_qS).aemeasurable hB_meas) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hB_meas] with x hx
      dsimp only [Function.comp_apply]
      rw [hq0_on hx]
    have hae_enn : (fun x => ENNReal.ofReal (q x)) =ᵐ[MeasureTheory.volume.restrict B]
        (fun x => ENNReal.ofReal (Mo362289Proof.q0 x)) :=
      (MeasureTheory.withDensity_eq_iff_of_sigmaFinite hm_q hm_q0).mp hrest
    have hae_real : q =ᵐ[MeasureTheory.volume.restrict B] Mo362289Proof.qS := by
      filter_upwards [hae_enn, MeasureTheory.ae_restrict_mem hB_meas] with x hx hBx
      have h1 := congrArg ENNReal.toReal hx
      rw [ENNReal.toReal_ofReal (hq_nn x),
        ENNReal.toReal_ofReal (Mo362289Proof.q0_nonneg x), hq0_on hBx] at h1
      exact h1
    have heqOn : Set.EqOn q Mo362289Proof.qS B :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real Metric.isOpen_ball hc_q hc_qS
    have hq_ev : q =ᶠ[nhds (1 / 2)] Mo362289Proof.qS :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds _ hδ) heqOn
    have hq_half : q (1 / 2) = Mo362289Proof.qS (1 / 2) := heqOn (Metric.mem_ball_self hδ)
    have hdd : deriv (deriv (fun x => Real.log (q x))) (1 / 2) =
        Mo362289Proof.qS2 (1 / 2) / Mo362289Proof.qS (1 / 2) :=
      (Filter.EventuallyEq.deriv_eq (hq_ev.fun_comp Real.log).deriv).trans
        Mo362289Proof.qS_log_second_deriv
    have hgt := Mo362289Proof.qS2_half_gt
    have hpos := Mo362289Proof.qS_half_pos
    have hdiv : 4 < Mo362289Proof.qS2 (1 / 2) / Mo362289Proof.qS (1 / 2) :=
      (lt_div_iff₀ hpos).mpr (by linarith)
    refine ⟨by rw [hq_half]; exact Mo362289Proof.qS_half_pos, ?_, ?_⟩
    · rw [hdd]
      linarith
    · rw [Mo362289Proof.p1_log_second_deriv hq_ev, hdd]
      linarith
