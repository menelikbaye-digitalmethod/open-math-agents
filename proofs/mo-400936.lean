import OMAStatements.S_mo_400936

namespace MO400936Proof

open MeasureTheory Set OMA.S_mo_400936
open scoped NNReal ENNReal

private lemma lap_pos (x a : S) : 0 < lap x a := Real.exp_pos _

private lemma lap_nonneg (x a : S) : 0 ≤ lap x a := (lap_pos x a).le

private lemma lap_le_one (x a : S) : lap x a ≤ 1 := by
  unfold lap
  rw [Real.exp_le_one_iff]
  nlinarith [x.coe_nonneg, a.coe_nonneg]

private lemma norm_lap_le_one (x a : S) : ‖lap x a‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (lap_nonneg x a)]
  exact lap_le_one x a

private lemma addExp_pos (x a : S) : 0 < addExp x a := Real.exp_pos _

private lemma addExp_nonneg (x a : S) : 0 ≤ addExp x a := (addExp_pos x a).le

private lemma addExp_le_one (x a : S) : addExp x a ≤ 1 := by
  unfold addExp
  rw [Real.exp_le_one_iff]
  linarith [x.coe_nonneg, a.coe_nonneg]

private lemma norm_addExp_le_one (x a : S) : ‖addExp x a‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (addExp_nonneg x a)]
  exact addExp_le_one x a

private lemma addExp_eq_mul (x a : S) : addExp x a = Real.exp (-(x : ℝ)) * lap 1 a := by
  simp only [addExp, lap, NNReal.coe_one, ← Real.exp_add]
  congr 1
  ring

private lemma continuous_lap_uncurry : Continuous (fun p : S × S => lap p.1 p.2) := by
  unfold lap
  exact Real.continuous_exp.comp
    (((continuous_subtype_val.comp continuous_fst).neg).mul
      (continuous_subtype_val.comp continuous_snd))

private lemma continuous_addExp_uncurry : Continuous (fun p : S × S => addExp p.1 p.2) := by
  unfold addExp
  exact Real.continuous_exp.comp
    (((continuous_subtype_val.comp continuous_fst).neg).sub
      (continuous_subtype_val.comp continuous_snd))

private lemma prob_real_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real univ = 1 := by
  simp [Measure.real]

private lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C (Filter.Eventually.of_forall hC)

private lemma integrable_lap_fst (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => lap z.1 z.2.1) ρ := by
  refine integrable_of_bounded ρ ?_ (fun z => norm_lap_le_one z.1 z.2.1)
  exact (continuous_lap_uncurry.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable.aestronglyMeasurable

private lemma integrable_lap_snd (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => lap z.1 z.2.2) ρ := by
  refine integrable_of_bounded ρ ?_ (fun z => norm_lap_le_one z.1 z.2.2)
  exact (continuous_lap_uncurry.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable.aestronglyMeasurable

private lemma integrable_lap_prod (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => lap z.1 z.2.1 * lap z.1 z.2.2) ρ := by
  refine integrable_of_bounded (C := 1) ρ ?_ fun z => ?_
  · exact ((continuous_lap_uncurry.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (continuous_lap_uncurry.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).measurable.aestronglyMeasurable
  · rw [norm_mul]
    calc ‖lap z.1 z.2.1‖ * ‖lap z.1 z.2.2‖ ≤ 1 * 1 :=
          mul_le_mul (norm_lap_le_one _ _) (norm_lap_le_one _ _) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

private lemma integrable_addExp_fst (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => addExp z.1 z.2.1) ρ := by
  refine integrable_of_bounded ρ ?_ (fun z => norm_addExp_le_one z.1 z.2.1)
  exact (continuous_addExp_uncurry.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable.aestronglyMeasurable

private lemma integrable_addExp_snd (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => addExp z.1 z.2.2) ρ := by
  refine integrable_of_bounded ρ ?_ (fun z => norm_addExp_le_one z.1 z.2.2)
  exact (continuous_addExp_uncurry.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable.aestronglyMeasurable

private lemma integrable_addExp_prod (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    Integrable (fun z : Triple => addExp z.1 z.2.1 * addExp z.1 z.2.2) ρ := by
  refine integrable_of_bounded (C := 1) ρ ?_ fun z => ?_
  · exact ((continuous_addExp_uncurry.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (continuous_addExp_uncurry.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).measurable.aestronglyMeasurable
  · rw [norm_mul]
    calc ‖addExp z.1 z.2.1‖ * ‖addExp z.1 z.2.2‖ ≤ 1 * 1 :=
          mul_le_mul (norm_addExp_le_one _ _) (norm_addExp_le_one _ _) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

private lemma cov_nonneg_of_antitone (ν : Measure S) [IsProbabilityMeasure ν]
    {f g : S → ℝ} (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hfg_int : Integrable (fun x => f x * g x) ν)
    (hf_anti : Antitone f) (hg_anti : Antitone g) :
    0 ≤ cov ν f g := by
  have h1 : ∀ x : S,
      ∫ y, (f x - f y) * (g x - g y) ∂ν =
        f x * g x - f x * (∫ y, g y ∂ν) - (∫ y, f y ∂ν) * g x + ∫ y, f y * g y ∂ν := by
    intro x
    have hsplit : (fun y => (f x - f y) * (g x - g y)) =
        (fun y => ((f x * g x - f x * g y) - f y * g x) + f y * g y) := by
      ext y; ring
    rw [hsplit]
    have h_c : Integrable (fun _ : S => f x * g x) ν := integrable_const _
    have h_fg1 : Integrable (fun y : S => f x * g y) ν := hg_int.const_mul (f x)
    have h_fg2 : Integrable (fun y : S => f y * g x) ν := hf_int.mul_const (g x)
    have h_1 : Integrable (fun y : S => f x * g x - f x * g y) ν := h_c.sub h_fg1
    have h_2 : Integrable (fun y : S => f x * g x - f x * g y - f y * g x) ν := h_1.sub h_fg2
    rw [integral_add h_2 hfg_int, integral_sub h_1 h_fg2, integral_sub h_c h_fg1,
      integral_const, prob_real_univ, one_smul,
      integral_const_mul, integral_mul_const]
  have h2 : ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂ν) ∂ν = 2 * cov ν f g := by
    simp_rw [h1]
    have h_a : Integrable (fun x : S => f x * (∫ y, g y ∂ν)) ν := hf_int.mul_const _
    have h_b : Integrable (fun x : S => (∫ y, f y ∂ν) * g x) ν := hg_int.const_mul _
    have h_c : Integrable (fun _ : S => ∫ y, f y * g y ∂ν) ν := integrable_const _
    have h_1 : Integrable (fun x : S => f x * g x - f x * (∫ y, g y ∂ν)) ν := hfg_int.sub h_a
    have h_2 : Integrable (fun x : S => f x * g x - f x * (∫ y, g y ∂ν) - (∫ y, f y ∂ν) * g x) ν :=
      h_1.sub h_b
    rw [integral_add h_2 h_c, integral_sub h_1 h_b, integral_sub hfg_int h_a,
      integral_mul_const, integral_const_mul,
      integral_const, prob_real_univ, one_smul]
    unfold cov
    ring
  have hnonneg : 0 ≤ ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂ν) ∂ν := by
    refine integral_nonneg fun x => integral_nonneg fun y => ?_
    rcases le_total x y with hxy | hyx
    · have hfx : f y ≤ f x := hf_anti hxy
      have hgx : g y ≤ g x := hg_anti hxy
      exact mul_nonneg (sub_nonneg.mpr hfx) (sub_nonneg.mpr hgx)
    · have hfx : f x ≤ f y := hf_anti hyx
      have hgx : g x ≤ g y := hg_anti hyx
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hfx) (sub_nonpos.mpr hgx)
  linarith

private lemma sharedCov_dirac_lap (μ : Measure Pair) [IsProbabilityMeasure μ] (t : S) :
    sharedCov ((Measure.dirac t).prod μ) lap = pairCov μ (lap t) (lap t) := by
  unfold sharedCov pairCov cov
  rw [integral_prod _ (integrable_lap_prod ((Measure.dirac t).prod μ)),
    integral_prod _ (integrable_lap_fst ((Measure.dirac t).prod μ)),
    integral_prod _ (integrable_lap_snd ((Measure.dirac t).prod μ)),
    integral_dirac, integral_dirac, integral_dirac]

private lemma sharedCov_dirac_zero_addExp (μ : Measure Pair) [IsProbabilityMeasure μ] :
    sharedCov ((Measure.dirac (0 : S)).prod μ) addExp = pairCov μ (lap 1) (lap 1) := by
  unfold sharedCov pairCov cov
  rw [integral_prod _ (integrable_addExp_prod ((Measure.dirac (0 : S)).prod μ)),
    integral_prod _ (integrable_addExp_fst ((Measure.dirac (0 : S)).prod μ)),
    integral_prod _ (integrable_addExp_snd ((Measure.dirac (0 : S)).prod μ)),
    integral_dirac, integral_dirac, integral_dirac]
  have h0 : ∀ a : S, addExp 0 a = lap 1 a := fun a => by
    rw [addExp_eq_mul]; simp
  simp_rw [h0]

private lemma clause1_lap (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) lap) ↔
      ∀ t, 0 ≤ pairCov μ (lap t) (lap t) := by
  constructor
  · intro h t
    rw [← sharedCov_dirac_lap μ t]
    exact h (Measure.dirac t)
  · intro h ν _
    let m1 : S → ℝ := fun x => ∫ z, lap x z.1 ∂μ
    let m2 : S → ℝ := fun x => ∫ z, lap x z.2 ∂μ
    have hm1_int : Integrable m1 ν := (integrable_lap_fst (ν.prod μ)).integral_prod_left
    have hm2_int : Integrable m2 ν := (integrable_lap_snd (ν.prod μ)).integral_prod_left
    have hprod_int : Integrable (fun x => ∫ z, lap x z.1 * lap x z.2 ∂μ) ν :=
      (integrable_lap_prod (ν.prod μ)).integral_prod_left
    have hm1_bound : ∀ x, ‖m1 x‖ ≤ 1 := fun x => by
      dsimp [m1]
      calc ‖∫ z, lap x z.1 ∂μ‖ ≤ ∫ z, ‖lap x z.1‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Pair, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun z => norm_lap_le_one x z.1)
        _ = 1 := by rw [integral_const, prob_real_univ, one_smul]
    have hm2_bound : ∀ x, ‖m2 x‖ ≤ 1 := fun x => by
      dsimp [m2]
      calc ‖∫ z, lap x z.2 ∂μ‖ ≤ ∫ z, ‖lap x z.2‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Pair, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun z => norm_lap_le_one x z.2)
        _ = 1 := by rw [integral_const, prob_real_univ, one_smul]
    have hm1m2_int : Integrable (fun x => m1 x * m2 x) ν := by
      refine integrable_of_bounded (C := 1) ν (hm1_int.aestronglyMeasurable.mul hm2_int.aestronglyMeasurable) fun x => ?_
      rw [norm_mul]
      calc ‖m1 x‖ * ‖m2 x‖ ≤ 1 * 1 :=
            mul_le_mul (hm1_bound x) (hm2_bound x) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hpc_int : Integrable (fun x => pairCov μ (lap x) (lap x)) ν := by
      have hfun : (fun x => pairCov μ (lap x) (lap x)) =
          (fun x => (∫ z, lap x z.1 * lap x z.2 ∂μ) - m1 x * m2 x) := rfl
      rw [hfun]
      exact hprod_int.sub hm1m2_int
    have hdecomp : sharedCov (ν.prod μ) lap =
        (∫ x, pairCov μ (lap x) (lap x) ∂ν) + cov ν m1 m2 := by
      unfold sharedCov cov
      rw [integral_prod _ (integrable_lap_prod (ν.prod μ)),
        integral_prod _ (integrable_lap_fst (ν.prod μ)),
        integral_prod _ (integrable_lap_snd (ν.prod μ))]
      have hsum : (fun x => ∫ z, lap x z.1 * lap x z.2 ∂μ) =
          (fun x => pairCov μ (lap x) (lap x) + m1 x * m2 x) := by
        ext x; unfold pairCov cov; dsimp [m1, m2]; ring
      rw [hsum, integral_add hpc_int hm1m2_int]
      dsimp [m1, m2]
      ring
    have hm1_anti : Antitone m1 := by
      intro x y hxy
      dsimp [m1]
      have hx_int : Integrable (fun z : Pair => lap x z.1) μ :=
        integrable_of_bounded μ
          ((continuous_lap_uncurry.comp (continuous_const.prodMk continuous_fst)).measurable.aestronglyMeasurable)
          (fun z => norm_lap_le_one x z.1)
      have hy_int : Integrable (fun z : Pair => lap y z.1) μ :=
        integrable_of_bounded μ
          ((continuous_lap_uncurry.comp (continuous_const.prodMk continuous_fst)).measurable.aestronglyMeasurable)
          (fun z => norm_lap_le_one y z.1)
      refine integral_mono hy_int hx_int fun z => ?_
      unfold lap
      exact Real.exp_le_exp.mpr (by nlinarith [show (x : ℝ) ≤ (y : ℝ) from hxy, z.1.coe_nonneg])
    have hm2_anti : Antitone m2 := by
      intro x y hxy
      dsimp [m2]
      have hx_int : Integrable (fun z : Pair => lap x z.2) μ :=
        integrable_of_bounded μ
          ((continuous_lap_uncurry.comp (continuous_const.prodMk continuous_snd)).measurable.aestronglyMeasurable)
          (fun z => norm_lap_le_one x z.2)
      have hy_int : Integrable (fun z : Pair => lap y z.2) μ :=
        integrable_of_bounded μ
          ((continuous_lap_uncurry.comp (continuous_const.prodMk continuous_snd)).measurable.aestronglyMeasurable)
          (fun z => norm_lap_le_one y z.2)
      refine integral_mono hy_int hx_int fun z => ?_
      unfold lap
      exact Real.exp_le_exp.mpr (by nlinarith [show (x : ℝ) ≤ (y : ℝ) from hxy, z.2.coe_nonneg])
    rw [hdecomp]
    exact add_nonneg (integral_nonneg fun x => h x)
      (cov_nonneg_of_antitone ν hm1_int hm2_int hm1m2_int hm1_anti hm2_anti)

private lemma clause1_addExp (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) addExp) ↔
      0 ≤ pairCov μ (lap 1) (lap 1) := by
  constructor
  · intro h
    rw [← sharedCov_dirac_zero_addExp μ]
    exact h (Measure.dirac 0)
  · intro h ν _
    let e : S → ℝ := fun x => Real.exp (-(x : ℝ))
    have he_cont : Continuous e := Real.continuous_exp.comp continuous_subtype_val.neg
    have he_bound : ∀ x, ‖e x‖ ≤ 1 := fun x => by
      dsimp [e]
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [x.coe_nonneg]
    have he_int : Integrable e ν := integrable_of_bounded ν he_cont.measurable.aestronglyMeasurable he_bound
    have hee_int : Integrable (fun x => e x * e x) ν := by
      refine integrable_of_bounded (C := 1) ν (he_cont.mul he_cont).measurable.aestronglyMeasurable fun x => ?_
      rw [norm_mul]
      calc ‖e x‖ * ‖e x‖ ≤ 1 * 1 := mul_le_mul (he_bound x) (he_bound x) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have he_anti : Antitone e := fun x y hxy =>
      Real.exp_le_exp.mpr (by linarith [show (x : ℝ) ≤ (y : ℝ) from hxy])
    have hprod : ∫ z, addExp z.1 z.2.1 * addExp z.1 z.2.2 ∂(ν.prod μ) =
        (∫ x, e x * e x ∂ν) * (∫ z, lap 1 z.1 * lap 1 z.2 ∂μ) := by
      rw [integral_prod _ (integrable_addExp_prod (ν.prod μ))]
      have hinner : ∀ x : S, ∫ z, addExp x z.1 * addExp x z.2 ∂μ =
          (e x * e x) * ∫ z, lap 1 z.1 * lap 1 z.2 ∂μ := fun x => by
        have hfun : (fun z : Pair => addExp x z.1 * addExp x z.2) =
            (fun z : Pair => (e x * e x) * (lap 1 z.1 * lap 1 z.2)) := by
          ext z; simp only [addExp_eq_mul, e]; ring
        rw [hfun, integral_const_mul]
      simp_rw [hinner]
      exact integral_mul_const _ _
    have hfst : ∫ z, addExp z.1 z.2.1 ∂(ν.prod μ) =
        (∫ x, e x ∂ν) * (∫ z, lap 1 z.1 ∂μ) := by
      rw [integral_prod _ (integrable_addExp_fst (ν.prod μ))]
      have hinner : ∀ x : S, ∫ z, addExp x z.1 ∂μ = e x * ∫ z, lap 1 z.1 ∂μ := fun x => by
        have hfun : (fun z : Pair => addExp x z.1) = (fun z : Pair => e x * lap 1 z.1) := by
          ext z; exact addExp_eq_mul x z.1
        rw [hfun, integral_const_mul]
      simp_rw [hinner]
      exact integral_mul_const _ _
    have hsnd : ∫ z, addExp z.1 z.2.2 ∂(ν.prod μ) =
        (∫ x, e x ∂ν) * (∫ z, lap 1 z.2 ∂μ) := by
      rw [integral_prod _ (integrable_addExp_snd (ν.prod μ))]
      have hinner : ∀ x : S, ∫ z, addExp x z.2 ∂μ = e x * ∫ z, lap 1 z.2 ∂μ := fun x => by
        have hfun : (fun z : Pair => addExp x z.2) = (fun z : Pair => e x * lap 1 z.2) := by
          ext z; exact addExp_eq_mul x z.2
        rw [hfun, integral_const_mul]
      simp_rw [hinner]
      exact integral_mul_const _ _
    have hdecomp : sharedCov (ν.prod μ) addExp =
        (∫ x, e x * e x ∂ν) * pairCov μ (lap 1) (lap 1) +
          cov ν e e * ((∫ z, lap 1 z.1 ∂μ) * (∫ z, lap 1 z.2 ∂μ)) := by
      unfold sharedCov pairCov cov
      rw [hprod, hfst, hsnd]
      ring
    rw [hdecomp]
    have hE2 : 0 ≤ ∫ x, e x * e x ∂ν := integral_nonneg fun x => mul_self_nonneg (e x)
    have hA : 0 ≤ ∫ z, lap 1 z.1 ∂μ := integral_nonneg fun z => lap_nonneg 1 z.1
    have hB : 0 ≤ ∫ z, lap 1 z.2 ∂μ := integral_nonneg fun z => lap_nonneg 1 z.2
    have hvar : 0 ≤ cov ν e e := cov_nonneg_of_antitone ν he_int he_int hee_int he_anti he_anti
    exact add_nonneg (mul_nonneg hE2 h) (mul_nonneg hvar (mul_nonneg hA hB))

private noncomputable def finDirac {α : Type*} [MeasurableSpace α] {k : ℕ}
    (p : Fin k → α) (w : Fin k → ℝ) : Measure α :=
  ∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (p i)

private lemma finDirac_isProb {α : Type*} [MeasurableSpace α] {k : ℕ}
    (p : Fin k → α) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (finDirac p w) := by
  constructor
  simp only [finDirac, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]

private lemma integral_finDirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {k : ℕ} (p : Fin k → α) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (f : α → ℝ) :
    ∫ x, f x ∂(finDirac p w) = ∑ i : Fin k, w i * f (p i) := by
  unfold finDirac
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable f (ENNReal.ofReal (w i) • Measure.dirac (p i)) := fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

private def pts6 : Fin 6 → Pair :=
  ![(0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)]

private noncomputable def wts6 : Fin 6 → ℝ :=
  ![1 / 9, 2 / 9, 2 / 9, 1 / 9, 2 / 9, 1 / 9]

private lemma clause2 :
    ∃ μ : Measure Pair, IsProbabilityMeasure μ ∧ ¬ PQD μ ∧
      ∀ t, pairCov μ (lap t) (lap t) = 0 := by
  let μ : Measure Pair := finDirac pts6 wts6
  have hw : ∀ i, 0 ≤ wts6 i := fun i => by fin_cases i <;> norm_num [wts6]
  have hsum : ∑ i : Fin 6, wts6 i = 1 := by
    simp [Fin.sum_univ_six, wts6]; norm_num
  refine ⟨μ, finDirac_isProb pts6 wts6 hw hsum, ?_, ?_⟩
  · intro hpqd
    have h01 := hpqd 0 1
    unfold pairCov cov at h01
    rw [integral_finDirac pts6 wts6 hw, integral_finDirac pts6 wts6 hw,
      integral_finDirac pts6 wts6 hw] at h01
    simp only [Fin.sum_univ_six, pts6, wts6, lowerEvent,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01
    norm_num at h01
  · intro t
    unfold pairCov cov
    rw [integral_finDirac pts6 wts6 hw, integral_finDirac pts6 wts6 hw,
      integral_finDirac pts6 wts6 hw]
    simp only [Fin.sum_univ_six, pts6, wts6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set r : ℝ := Real.exp (-(t : ℝ))
    have h0 : lap t 0 = 1 := by simp [lap]
    have h1 : lap t 1 = r := by simp [lap, r]
    have h2 : lap t 2 = r * r := by
      simp only [lap, NNReal.coe_ofNat, r, ← Real.exp_add]
      congr 1; ring
    rw [h0, h1, h2]
    ring

private lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ min 1 |u - v| := by
  refine le_min ?_ ?_
  · have hu1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hv1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hu0 : 0 < Real.exp (-u) := Real.exp_pos _
    have hv0 : 0 < Real.exp (-v) := Real.exp_pos _
    rw [abs_le]
    constructor <;> linarith
  · rcases le_total u v with huv | hvu
    · have hexp_le : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonpos (sub_nonpos.mpr huv)]
      have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
        have := Real.add_one_le_exp (-(v - u))
        linarith
      have h2 : 0 ≤ 1 - Real.exp (-(v - u)) := by
        have : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      rw [hfac]
      nlinarith
    · have hexp_le : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), abs_of_nonneg (sub_nonneg.mpr hvu)]
      have hfac : Real.exp (-v) - Real.exp (-u) = Real.exp (-v) * (1 - Real.exp (-(u - v))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have h1 : 1 - (u - v) ≤ Real.exp (-(u - v)) := by
        have := Real.add_one_le_exp (-(u - v))
        linarith
      have h2 : 0 ≤ 1 - Real.exp (-(u - v)) := by
        have : Real.exp (-(u - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have h3 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
      nlinarith

private lemma covarianceLower_general (ρ : Measure Triple) [IsProbabilityMeasure ρ]
    {f g h : Triple → ℝ}
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hff_int : Integrable (fun z => f z * f z) ρ)
    (hgg_int : Integrable (fun z => g z * g z) ρ)
    (hfg_int : Integrable (fun z => f z * g z) ρ)
    (hh2_int : Integrable (fun z => (h z) ^ 2) ρ)
    (hle : ∀ z, |f z - g z| ≤ h z) :
    cov ρ f f + cov ρ g g - ∫ z, (h z) ^ 2 ∂ρ ≤ 2 * cov ρ f g := by
  have hsub_int : Integrable (fun z => f z * f z - 2 * (f z * g z)) ρ :=
    hff_int.sub (hfg_int.const_mul 2)
  have hdiff_sq_int : Integrable (fun z => (f z - g z) ^ 2) ρ := by
    have hfun : (fun z => (f z - g z) ^ 2) =
        (fun z => f z * f z - 2 * (f z * g z) + g z * g z) := by
      ext z; ring
    rw [hfun]
    exact hsub_int.add hgg_int
  have hid : cov ρ f f + cov ρ g g - 2 * cov ρ f g =
      (∫ z, (f z - g z) ^ 2 ∂ρ) - (∫ z, (f z - g z) ∂ρ) ^ 2 := by
    have hfun : (fun z => (f z - g z) ^ 2) =
        (fun z => f z * f z - 2 * (f z * g z) + g z * g z) := by
      ext z; ring
    rw [hfun, integral_add hsub_int hgg_int,
      integral_sub hff_int (hfg_int.const_mul 2), integral_const_mul,
      integral_sub hf_int hg_int]
    unfold cov
    ring
  have hmono : ∫ z, (f z - g z) ^ 2 ∂ρ ≤ ∫ z, (h z) ^ 2 ∂ρ := by
    refine integral_mono hdiff_sq_int hh2_int fun z => ?_
    rw [← sq_abs (f z - g z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle z) 2
  have hsq : 0 ≤ (∫ z, (f z - g z) ∂ρ) ^ 2 := sq_nonneg _
  linarith

private lemma clause3 (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    covarianceLower ρ lap (fun x => (x : ℝ)) ≤ 2 * sharedCov ρ lap ∧
    covarianceLower ρ addExp (fun _ => 1) ≤ 2 * sharedCov ρ addExp := by
  have hff_lap : Integrable (fun z : Triple => lap z.1 z.2.1 * lap z.1 z.2.1) ρ := by
    refine integrable_of_bounded (C := 1) ρ
      ((integrable_lap_fst ρ).aestronglyMeasurable.mul (integrable_lap_fst ρ).aestronglyMeasurable)
      fun z => by
        rw [norm_mul]
        calc ‖lap z.1 z.2.1‖ * ‖lap z.1 z.2.1‖ ≤ 1 * 1 :=
              mul_le_mul (norm_lap_le_one _ _) (norm_lap_le_one _ _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
  have hgg_lap : Integrable (fun z : Triple => lap z.1 z.2.2 * lap z.1 z.2.2) ρ := by
    refine integrable_of_bounded (C := 1) ρ
      ((integrable_lap_snd ρ).aestronglyMeasurable.mul (integrable_lap_snd ρ).aestronglyMeasurable)
      fun z => by
        rw [norm_mul]
        calc ‖lap z.1 z.2.2‖ * ‖lap z.1 z.2.2‖ ≤ 1 * 1 :=
              mul_le_mul (norm_lap_le_one _ _) (norm_lap_le_one _ _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
  have hff_add : Integrable (fun z : Triple => addExp z.1 z.2.1 * addExp z.1 z.2.1) ρ := by
    refine integrable_of_bounded (C := 1) ρ
      ((integrable_addExp_fst ρ).aestronglyMeasurable.mul (integrable_addExp_fst ρ).aestronglyMeasurable)
      fun z => by
        rw [norm_mul]
        calc ‖addExp z.1 z.2.1‖ * ‖addExp z.1 z.2.1‖ ≤ 1 * 1 :=
              mul_le_mul (norm_addExp_le_one _ _) (norm_addExp_le_one _ _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
  have hgg_add : Integrable (fun z : Triple => addExp z.1 z.2.2 * addExp z.1 z.2.2) ρ := by
    refine integrable_of_bounded (C := 1) ρ
      ((integrable_addExp_snd ρ).aestronglyMeasurable.mul (integrable_addExp_snd ρ).aestronglyMeasurable)
      fun z => by
        rw [norm_mul]
        calc ‖addExp z.1 z.2.2‖ * ‖addExp z.1 z.2.2‖ ≤ 1 * 1 :=
              mul_le_mul (norm_addExp_le_one _ _) (norm_addExp_le_one _ _) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
  have hcont_first : Continuous firstValue :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hcont_second : Continuous secondValue :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  constructor
  · let h : Triple → ℝ := fun z => min 1 ((z.1 : ℝ) * |firstValue z - secondValue z|)
    have hh_nonneg : ∀ z, 0 ≤ h z := fun z =>
      le_min (by norm_num) (mul_nonneg z.1.coe_nonneg (abs_nonneg _))
    have hh_le_one : ∀ z, h z ≤ 1 := fun z => min_le_left _ _
    have hh_cont : Continuous h :=
      continuous_const.min ((continuous_subtype_val.comp continuous_fst).mul (hcont_first.sub hcont_second).abs)
    have hh2_int : Integrable (fun z => (h z) ^ 2) ρ := by
      refine integrable_of_bounded (C := 1) ρ (hh_cont.pow 2).measurable.aestronglyMeasurable fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hh_nonneg z, hh_le_one z]
    refine covarianceLower_general ρ (integrable_lap_fst ρ) (integrable_lap_snd ρ)
      hff_lap hgg_lap (integrable_lap_prod ρ) hh2_int fun z => ?_
    have h1 := abs_exp_neg_sub_le (mul_nonneg z.1.coe_nonneg z.2.1.coe_nonneg)
      (mul_nonneg z.1.coe_nonneg z.2.2.coe_nonneg)
    have heq : |(z.1 : ℝ) * (z.2.1 : ℝ) - (z.1 : ℝ) * (z.2.2 : ℝ)| =
        (z.1 : ℝ) * |firstValue z - secondValue z| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg z.1.coe_nonneg]
      rfl
    simpa only [lap, neg_mul, heq, h] using h1
  · let h : Triple → ℝ := fun z => min 1 (1 * |firstValue z - secondValue z|)
    have hh_nonneg : ∀ z, 0 ≤ h z := fun z =>
      le_min (by norm_num) (mul_nonneg (by norm_num) (abs_nonneg _))
    have hh_le_one : ∀ z, h z ≤ 1 := fun z => min_le_left _ _
    have hh_cont : Continuous h :=
      continuous_const.min (continuous_const.mul (hcont_first.sub hcont_second).abs)
    have hh2_int : Integrable (fun z => (h z) ^ 2) ρ := by
      refine integrable_of_bounded (C := 1) ρ (hh_cont.pow 2).measurable.aestronglyMeasurable fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hh_nonneg z, hh_le_one z]
    refine covarianceLower_general ρ (integrable_addExp_fst ρ) (integrable_addExp_snd ρ)
      hff_add hgg_add (integrable_addExp_prod ρ) hh2_int fun z => ?_
    have h1 := abs_exp_neg_sub_le (add_nonneg z.1.coe_nonneg z.2.1.coe_nonneg)
      (add_nonneg z.1.coe_nonneg z.2.2.coe_nonneg)
    have heq : |((z.1 : ℝ) + (z.2.1 : ℝ)) - ((z.1 : ℝ) + (z.2.2 : ℝ))| =
        1 * |firstValue z - secondValue z| := by
      rw [one_mul]; congr 1; unfold firstValue secondValue; ring
    have harg1 : -((z.1 : ℝ) + (z.2.1 : ℝ)) = -(z.1 : ℝ) - (z.2.1 : ℝ) := by ring
    have harg2 : -((z.1 : ℝ) + (z.2.2 : ℝ)) = -(z.1 : ℝ) - (z.2.2 : ℝ) := by ring
    simpa only [addExp, harg1, harg2, heq, h] using h1

private def pts2 : Fin 2 → Triple :=
  ![(3, (1, 0)), (1, (2, 3))]

private noncomputable def wts2 : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

private lemma clause4 :
    ∃ ρ : Measure Triple, IsProbabilityMeasure ρ ∧
      0 < cov ρ firstValue firstValue ∧ 0 < cov ρ secondValue secondValue ∧ pearson ρ = 1 ∧
      sharedCov ρ lap < 0 ∧ sharedCov ρ addExp < 0 := by
  let ρ : Measure Triple := finDirac pts2 wts2
  have hw : ∀ i, 0 ≤ wts2 i := fun i => by fin_cases i <;> norm_num [wts2]
  have hsum : ∑ i : Fin 2, wts2 i = 1 := by simp [Fin.sum_univ_two, wts2]; norm_num
  have hcov_two : ∀ f g : Triple → ℝ,
      cov ρ f g = (f (pts2 0) - f (pts2 1)) * (g (pts2 0) - g (pts2 1)) / 4 := fun f g => by
    unfold cov
    rw [integral_finDirac pts2 wts2 hw, integral_finDirac pts2 wts2 hw,
      integral_finDirac pts2 wts2 hw]
    simp only [Fin.sum_univ_two, wts2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hvar1 : cov ρ firstValue firstValue = 1 / 4 := by
    rw [hcov_two]; norm_num [pts2, firstValue]
  have hvar2 : cov ρ secondValue secondValue = 9 / 4 := by
    rw [hcov_two]; norm_num [pts2, secondValue]
  have hcov12 : cov ρ firstValue secondValue = 3 / 4 := by
    rw [hcov_two]; norm_num [pts2, firstValue, secondValue]
  refine ⟨ρ, finDirac_isProb pts2 wts2 hw hsum, by linarith, by linarith, ?_, ?_, ?_⟩
  · unfold pearson
    rw [hcov12, hvar1, hvar2]
    have hsq : Real.sqrt (1 / 4 * (9 / 4)) = 3 / 4 := by
      rw [show (1 / 4 : ℝ) * (9 / 4) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  · unfold sharedCov
    rw [hcov_two]
    simp only [pts2, Matrix.cons_val_zero, Matrix.cons_val_one, lap,
      NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_zero]
    have h1 : Real.exp (-3 * 1) < Real.exp (-1 * 2) := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : Real.exp (-1 * 3) < Real.exp (-3 * 0) := Real.exp_lt_exp.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2)) (by norm_num)
  · unfold sharedCov
    rw [hcov_two]
    simp only [pts2, Matrix.cons_val_zero, Matrix.cons_val_one, addExp,
      NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_zero]
    have h1 : Real.exp (-3 - 1) < Real.exp (-1 - 2) := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : Real.exp (-1 - 3) < Real.exp (-3 - 0) := Real.exp_lt_exp.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2)) (by norm_num)

theorem main_proof :
    (∀ (μ : Measure Pair) [IsProbabilityMeasure μ],
      ((∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) lap) ↔
        ∀ t, 0 ≤ pairCov μ (lap t) (lap t)) ∧
      ((∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) addExp) ↔
        0 ≤ pairCov μ (lap 1) (lap 1))) ∧
    (∃ μ : Measure Pair, IsProbabilityMeasure μ ∧ ¬ PQD μ ∧
      ∀ t, pairCov μ (lap t) (lap t) = 0) ∧
    (∀ (ρ : Measure Triple) [IsProbabilityMeasure ρ],
      covarianceLower ρ lap (fun x => (x:ℝ)) ≤ 2*sharedCov ρ lap ∧
      covarianceLower ρ addExp (fun _ => 1) ≤ 2*sharedCov ρ addExp) ∧
    (∃ ρ : Measure Triple, IsProbabilityMeasure ρ ∧
      0 < cov ρ firstValue firstValue ∧ 0 < cov ρ secondValue secondValue ∧ pearson ρ = 1 ∧
      sharedCov ρ lap < 0 ∧ sharedCov ρ addExp < 0) :=
  ⟨fun μ _ => ⟨clause1_lap μ, clause1_addExp μ⟩, clause2, fun ρ _ => clause3 ρ, clause4⟩

end MO400936Proof

theorem OMA.solution : type_of% @OMA.S_mo_400936.main := MO400936Proof.main_proof
