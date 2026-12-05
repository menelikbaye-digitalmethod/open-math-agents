import OMAStatements.S_mo_378906

open MeasureTheory Set

namespace DisproofMo378906

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private noncomputable def μ : Measure ℝ := volume.restrict I01

private lemma μ_univ : μ Set.univ = 1 := by
  simp [μ, I01, Real.volume_Icc]

private instance : IsFiniteMeasure μ := by
  constructor
  rw [μ_univ]
  exact ENNReal.one_lt_top

private lemma integral_I01_eq_intervalIntegral (φ : ℝ → ℝ) :
    ∫ x, φ x ∂μ = ∫ x in (0 : ℝ)..1, φ x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rfl

private noncomputable def clamp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then f 0 else if 1 < x then f 1 else f x

private lemma clamp_eq_on {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ I01) : clamp f x = f x := by
  unfold clamp
  rw [if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]

private lemma monotone_clamp {f : ℝ → ℝ} (hf : MonotoneOn f I01) : Monotone (clamp f) := by
  intro x y hxy
  have h0 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
  unfold clamp
  split_ifs with hx0 hy0 hy1 hx1 hy0' hy1' hy0'' hy1''
  · exact le_rfl
  · exact hf h0 h1 zero_le_one
  · exact hf h0 ⟨not_lt.mp hy0, not_lt.mp hy1⟩ (not_lt.mp hy0)
  · linarith
  · exact le_rfl
  · linarith
  · linarith
  · exact hf ⟨not_lt.mp hx0, not_lt.mp hx1⟩ h1 (not_lt.mp hx1)
  · exact hf ⟨not_lt.mp hx0, not_lt.mp hx1⟩ ⟨not_lt.mp hy0'', not_lt.mp hy1''⟩ hxy

private lemma clamp_bounds {f : ℝ → ℝ} (hf : MonotoneOn f I01) (x : ℝ) :
    f 0 ≤ clamp f x ∧ clamp f x ≤ f 1 := by
  unfold clamp
  split_ifs with hx0 hx1
  · exact ⟨le_rfl, hf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one⟩
  · exact ⟨hf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one, le_rfl⟩
  · exact ⟨hf ⟨le_rfl, zero_le_one⟩ ⟨not_lt.mp hx0, not_lt.mp hx1⟩ (not_lt.mp hx0),
      hf ⟨not_lt.mp hx0, not_lt.mp hx1⟩ ⟨zero_le_one, le_rfl⟩ (not_lt.mp hx1)⟩

private lemma mul_exp_sub_ge {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v - u ≤ v * Real.exp v - u * Real.exp u := by
  have heu : 1 ≤ Real.exp u := Real.one_le_exp hu
  have heuv : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have hev : 1 ≤ Real.exp v := heu.trans heuv
  nlinarith

private lemma measurable_clamp {f : ℝ → ℝ} (hf : MonotoneOn f I01) : Measurable (clamp f) :=
  (monotone_clamp hf).measurable

private lemma integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {φ : α → ℝ} (hm : Measurable φ)
    (C : ℝ) (hC : ∀ a, ‖φ a‖ ≤ C) : Integrable φ ν :=
  Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

end DisproofMo378906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378906.main) := by
  open DisproofMo378906 in
  rintro ⟨f, g, hf_mono, hg_mono, hf0, hg0, hf_nonneg, hg_pos, heq1, heq2⟩
  let f' : ℝ → ℝ := clamp f
  let g' : ℝ → ℝ := clamp g
  have hf'_mono : Monotone f' := monotone_clamp hf_mono
  have hg'_mono : Monotone g' := monotone_clamp hg_mono
  have hf'_meas : Measurable f' := measurable_clamp hf_mono
  have hg'_meas : Measurable g' := measurable_clamp hg_mono
  have hf'_bounds : ∀ x, 0 ≤ f' x ∧ f' x ≤ f 1 := fun x => by
    have h := clamp_bounds hf_mono x
    rwa [hf0] at h
  have hg'_bounds : ∀ y, 1 ≤ g' y ∧ g' y ≤ g 1 := fun y => by
    have h := clamp_bounds hg_mono y
    rwa [hg0] at h
  have hg1_pos : 0 < g 1 := by
    have h := (hg'_bounds 1).1
    have h2 := (hg'_bounds 1).2
    linarith
  have hg'_pos : ∀ y, 0 < g' y := fun y => by linarith [(hg'_bounds y).1]
  have hf1_nonneg : 0 ≤ f 1 := by linarith [(hf'_bounds 0).1, (hf'_bounds 0).2]
  -- Rewrite eq1 and eq2 in terms of f', g' and μ
  have h1 : ∀ x ∈ I01,
      ∫ y, 1 / g' y * Real.exp (f' x / g' y) * (x + f' x / g' y - f' x) ∂μ = 0 := by
    intro x hx
    rw [integral_I01_eq_intervalIntegral]
    have hcongr : ∫ y in (0 : ℝ)..1,
        1 / g' y * Real.exp (f' x / g' y) * (x + f' x / g' y - f' x) =
        ∫ y in (0 : ℝ)..1, 1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le zero_le_one] at hy
      dsimp only [f', g']
      rw [clamp_eq_on hx, clamp_eq_on hy]
    rw [hcongr]
    exact heq1 x hx
  have h2 : ∀ y ∈ I01,
      ∫ x, f' x / g' y ^ 2 * Real.exp (f' x / g' y) * (y + f' x / g' y - f' x) ∂μ = 0 := by
    intro y hy
    rw [integral_I01_eq_intervalIntegral]
    have hcongr : ∫ x in (0 : ℝ)..1,
        f' x / g' y ^ 2 * Real.exp (f' x / g' y) * (y + f' x / g' y - f' x) =
        ∫ x in (0 : ℝ)..1, f x / g y ^ 2 * Real.exp (f x / g y) * (y + f x / g y - f x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      dsimp only [f', g']
      rw [clamp_eq_on hx, clamp_eq_on hy]
    rw [hcongr]
    exact heq2 y hy
  -- Step 1: f' (1/4) < f' (1/2)
  have hf_strict : f' (1 / 4) < f' (1 / 2) := by
    have hle : f' (1 / 4) ≤ f' (1 / 2) := hf'_mono (by norm_num)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h14 : (1 / 4 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
    have h12 : (1 / 2 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
    let u := f' (1 / 4)
    have hu_nn : 0 ≤ u := (hf'_bounds (1 / 4)).1
    let φ₁ : ℝ → ℝ := fun y => 1 / g' y * Real.exp (u / g' y) * (1 / 2 + u / g' y - u)
    let φ₂ : ℝ → ℝ := fun y => 1 / g' y * Real.exp (u / g' y) * (1 / 4 + u / g' y - u)
    have hφ₁_int : Integrable φ₁ μ := by
      refine integrable_of_bounded_measurable ?_ (Real.exp u * (1 / 2 + 2 * u)) fun y => ?_
      · fun_prop
      · have hgy1 : 1 ≤ g' y := (hg'_bounds y).1
        have hgy_pos : 0 < g' y := hg'_pos y
        have h1g : 1 / g' y ≤ 1 := by rw [div_le_one hgy_pos]; exact hgy1
        have hug : u / g' y ≤ u := div_le_self hu_nn hgy1
        have hug_nn : 0 ≤ u / g' y := div_nonneg hu_nn hgy_pos.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (Real.exp_nonneg _)]
        have hexp : Real.exp (u / g' y) ≤ Real.exp u := Real.exp_le_exp.mpr hug
        have hlin : |1 / 2 + u / g' y - u| ≤ 1 / 2 + 2 * u := by
          rw [abs_le]
          constructor <;> linarith
        have h1e : 1 / g' y * Real.exp (u / g' y) ≤ Real.exp u := by
          calc 1 / g' y * Real.exp (u / g' y)
              ≤ 1 * Real.exp u := mul_le_mul h1g hexp (Real.exp_nonneg _) zero_le_one
            _ = Real.exp u := one_mul _
        exact mul_le_mul h1e hlin (abs_nonneg _) (Real.exp_nonneg _)
    have hφ₂_int : Integrable φ₂ μ := by
      refine integrable_of_bounded_measurable ?_ (Real.exp u * (1 / 4 + 2 * u)) fun y => ?_
      · fun_prop
      · have hgy1 : 1 ≤ g' y := (hg'_bounds y).1
        have hgy_pos : 0 < g' y := hg'_pos y
        have h1g : 1 / g' y ≤ 1 := by rw [div_le_one hgy_pos]; exact hgy1
        have hug : u / g' y ≤ u := div_le_self hu_nn hgy1
        have hug_nn : 0 ≤ u / g' y := div_nonneg hu_nn hgy_pos.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (Real.exp_nonneg _)]
        have hexp : Real.exp (u / g' y) ≤ Real.exp u := Real.exp_le_exp.mpr hug
        have hlin : |1 / 4 + u / g' y - u| ≤ 1 / 4 + 2 * u := by
          rw [abs_le]
          constructor <;> linarith
        have h1e : 1 / g' y * Real.exp (u / g' y) ≤ Real.exp u := by
          calc 1 / g' y * Real.exp (u / g' y)
              ≤ 1 * Real.exp u := mul_le_mul h1g hexp (Real.exp_nonneg _) zero_le_one
            _ = Real.exp u := one_mul _
        exact mul_le_mul h1e hlin (abs_nonneg _) (Real.exp_nonneg _)
    have hI1 : ∫ y, φ₁ y ∂μ = 0 := by
      have := h1 (1 / 2) h12
      simpa only [φ₁, u, heq] using this
    have hI2 : ∫ y, φ₂ y ∂μ = 0 := h1 (1 / 4) h14
    have hdiff_zero : ∫ y, (φ₁ y - φ₂ y) ∂μ = 0 := by
      rw [integral_sub hφ₁_int hφ₂_int, hI1, hI2, sub_self]
    have hdiff_lb : ∀ y, 1 / (4 * g 1) ≤ φ₁ y - φ₂ y := fun y => by
      have hsub : φ₁ y - φ₂ y = 1 / g' y * Real.exp (u / g' y) * (1 / 4) := by
        simp only [φ₁, φ₂]; ring
      rw [hsub]
      have hgy_le : g' y ≤ g 1 := (hg'_bounds y).2
      have hgy_pos : 0 < g' y := hg'_pos y
      have hinv : 1 / g 1 ≤ 1 / g' y := one_div_le_one_div_of_le hgy_pos hgy_le
      have hexp : 1 ≤ Real.exp (u / g' y) := Real.one_le_exp (div_nonneg hu_nn hgy_pos.le)
      have hprod : 1 / g 1 ≤ 1 / g' y * Real.exp (u / g' y) := by
        calc 1 / g 1 ≤ 1 / g' y := hinv
          _ = 1 / g' y * 1 := (mul_one _).symm
          _ ≤ 1 / g' y * Real.exp (u / g' y) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      calc 1 / (4 * g 1) = (1 / g 1) * (1 / 4) := by ring
        _ ≤ 1 / g' y * Real.exp (u / g' y) * (1 / 4) :=
          mul_le_mul_of_nonneg_right hprod (by norm_num)
    have hmono := integral_mono (integrable_const (1 / (4 * g 1))) (hφ₁_int.sub hφ₂_int) hdiff_lb
    change ∫ x, 1 / (4 * g 1) ∂μ ≤ ∫ y, (φ₁ y - φ₂ y) ∂μ at hmono
    rw [hdiff_zero, integral_const] at hmono
    simp only [Measure.real, μ_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
    have hpos : 0 < 1 / (4 * g 1) := by positivity
    linarith
  -- Step 2: Double integral symmetrization on μ × μ
  let h : ℝ → ℝ → ℝ := fun x y => (f' x / g' y) * Real.exp (f' x / g' y)
  let clampId : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hclampId_meas : Measurable clampId :=
    measurable_const.max (measurable_const.min measurable_id)
  have hclampId_eq : ∀ x ∈ I01, clampId x = x := fun x hx => by
    simp only [clampId, min_eq_right hx.2, max_eq_right hx.1]
  have hclampId_bounds : ∀ x, 0 ≤ clampId x ∧ clampId x ≤ 1 := fun x => by
    refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let F₁ : ℝ × ℝ → ℝ := fun p => h p.1 p.2 * (clampId p.1 + f' p.1 / g' p.2 - f' p.1)
  let F₂ : ℝ × ℝ → ℝ := fun p => h p.1 p.2 * (clampId p.2 + f' p.1 / g' p.2 - f' p.1)
  have hh_bound : ∀ x y, 0 ≤ h x y ∧ h x y ≤ f 1 * Real.exp (f 1) := fun x y => by
    have hfx := hf'_bounds x
    have hgy := hg'_bounds y
    have hfg_nn : 0 ≤ f' x / g' y := div_nonneg hfx.1 (by linarith)
    have hfg_le : f' x / g' y ≤ f 1 := (div_le_self hfx.1 hgy.1).trans hfx.2
    refine ⟨mul_nonneg hfg_nn (Real.exp_nonneg _), ?_⟩
    exact mul_le_mul hfg_le (Real.exp_le_exp.mpr hfg_le) (Real.exp_nonneg _) hf1_nonneg
  have hF₁_int : Integrable F₁ (μ.prod μ) := by
    refine integrable_of_bounded_measurable ?_
      ((f 1 * Real.exp (f 1)) * (1 + 2 * f 1)) fun p => ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => f' p.1) := hf'_meas.comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × ℝ => g' p.2) := hg'_meas.comp measurable_snd
      have hm3 : Measurable (fun p : ℝ × ℝ => clampId p.1) := hclampId_meas.comp measurable_fst
      have hmh : Measurable (fun p : ℝ × ℝ => h p.1 p.2) :=
        (hm1.div hm2).mul (Real.measurable_exp.comp (hm1.div hm2))
      exact hmh.mul ((hm3.add (hm1.div hm2)).sub hm1)
    · have hb := hh_bound p.1 p.2
      have hfx := hf'_bounds p.1
      have hgy := hg'_bounds p.2
      have hcx := hclampId_bounds p.1
      have hfg_nn : 0 ≤ f' p.1 / g' p.2 := div_nonneg hfx.1 (by linarith)
      have hfg_le : f' p.1 / g' p.2 ≤ f 1 := (div_le_self hfx.1 hgy.1).trans hfx.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      have hlin : |clampId p.1 + f' p.1 / g' p.2 - f' p.1| ≤ 1 + 2 * f 1 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hb.2 hlin (abs_nonneg _) (mul_nonneg hf1_nonneg (Real.exp_nonneg _))
  have hF₂_int : Integrable F₂ (μ.prod μ) := by
    refine integrable_of_bounded_measurable ?_
      ((f 1 * Real.exp (f 1)) * (1 + 2 * f 1)) fun p => ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => f' p.1) := hf'_meas.comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × ℝ => g' p.2) := hg'_meas.comp measurable_snd
      have hm3 : Measurable (fun p : ℝ × ℝ => clampId p.2) := hclampId_meas.comp measurable_snd
      have hmh : Measurable (fun p : ℝ × ℝ => h p.1 p.2) :=
        (hm1.div hm2).mul (Real.measurable_exp.comp (hm1.div hm2))
      exact hmh.mul ((hm3.add (hm1.div hm2)).sub hm1)
    · have hb := hh_bound p.1 p.2
      have hfx := hf'_bounds p.1
      have hgy := hg'_bounds p.2
      have hcy := hclampId_bounds p.2
      have hfg_nn : 0 ≤ f' p.1 / g' p.2 := div_nonneg hfx.1 (by linarith)
      have hfg_le : f' p.1 / g' p.2 ≤ f 1 := (div_le_self hfx.1 hgy.1).trans hfx.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      have hlin : |clampId p.2 + f' p.1 / g' p.2 - f' p.1| ≤ 1 + 2 * f 1 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hb.2 hlin (abs_nonneg _) (mul_nonneg hf1_nonneg (Real.exp_nonneg _))
  have hIF₁ : ∫ p, F₁ p ∂(μ.prod μ) = 0 := by
    rw [MeasureTheory.integral_prod F₁ hF₁_int]
    have hae : ∀ᵐ x ∂μ, (∫ y, F₁ (x, y) ∂μ) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have heq_fun : (fun y => F₁ (x, y)) =
          fun y => f' x * (1 / g' y * Real.exp (f' x / g' y) * (x + f' x / g' y - f' x)) := by
        ext y
        simp only [F₁, h, hclampId_eq x hx]
        ring
      rw [heq_fun, integral_const_mul, h1 x hx, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hIF₂ : ∫ p, F₂ p ∂(μ.prod μ) = 0 := by
    rw [MeasureTheory.integral_prod_symm F₂ hF₂_int]
    have hae : ∀ᵐ y ∂μ, (∫ x, F₂ (x, y) ∂μ) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hgy_ne : g' y ≠ 0 := (hg'_pos y).ne'
      have heq_fun : (fun x => F₂ (x, y)) =
          fun x => g' y * (f' x / g' y ^ 2 * Real.exp (f' x / g' y) * (y + f' x / g' y - f' x)) := by
        ext x
        simp only [F₂, h, hclampId_eq y hy]
        field_simp [hgy_ne]
      rw [heq_fun, integral_const_mul, h2 y hy, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  let K : ℝ × ℝ → ℝ := fun p => h p.1 p.2 * (clampId p.1 - clampId p.2)
  have hK_eq : K = fun p => F₁ p - F₂ p := by
    ext p; simp only [K, F₁, F₂]; ring
  have hK_int : Integrable K (μ.prod μ) := by
    rw [hK_eq]; exact hF₁_int.sub hF₂_int
  have hIK : ∫ p, K p ∂(μ.prod μ) = 0 := by
    rw [hK_eq, integral_sub hF₁_int hF₂_int, hIF₁, hIF₂, sub_self]
  let K_swap : ℝ × ℝ → ℝ := fun p => h p.2 p.1 * (clampId p.2 - clampId p.1)
  have hKswap_int : Integrable K_swap (μ.prod μ) := by
    refine integrable_of_bounded_measurable ?_ (f 1 * Real.exp (f 1)) fun p => ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => f' p.2) := hf'_meas.comp measurable_snd
      have hm2 : Measurable (fun p : ℝ × ℝ => g' p.1) := hg'_meas.comp measurable_fst
      have hm3 : Measurable (fun p : ℝ × ℝ => clampId p.2) := hclampId_meas.comp measurable_snd
      have hm4 : Measurable (fun p : ℝ × ℝ => clampId p.1) := hclampId_meas.comp measurable_fst
      have hmh : Measurable (fun p : ℝ × ℝ => h p.2 p.1) :=
        (hm1.div hm2).mul (Real.measurable_exp.comp (hm1.div hm2))
      exact hmh.mul (hm3.sub hm4)
    · have hb := hh_bound p.2 p.1
      have hc1 := hclampId_bounds p.1
      have hc2 := hclampId_bounds p.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      have hdiff : |clampId p.2 - clampId p.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc h p.2 p.1 * |clampId p.2 - clampId p.1|
          ≤ (f 1 * Real.exp (f 1)) * 1 :=
            mul_le_mul hb.2 hdiff (abs_nonneg _) (mul_nonneg hf1_nonneg (Real.exp_nonneg _))
        _ = f 1 * Real.exp (f 1) := mul_one _
  have hIKswap : ∫ p, K_swap p ∂(μ.prod μ) = 0 := by
    rw [MeasureTheory.integral_prod_symm K_swap hKswap_int, ← MeasureTheory.integral_prod K hK_int]
    exact hIK
  let G : ℝ × ℝ → ℝ := fun p => (h p.1 p.2 - h p.2 p.1) * (clampId p.1 - clampId p.2)
  have hG_eq : G = fun p => K p + K_swap p := by
    ext p; simp only [G, K, K_swap]; ring
  have hG_int : Integrable G (μ.prod μ) := by
    rw [hG_eq]; exact hK_int.add hKswap_int
  have hIG : ∫ p, G p ∂(μ.prod μ) = 0 := by
    rw [hG_eq, integral_add hK_int hKswap_int, hIK, hIKswap, add_zero]
  -- Step 3: G ≥ 0 everywhere, and G ≥ δ / 4 on [1/2, 1] × [0, 1/4]
  have hG_nonneg : ∀ p, 0 ≤ G p := fun p => by
    have hmono_id : Monotone clampId := fun a b hab =>
      max_le_max_left 0 (min_le_min_left 1 hab)
    rcases le_total p.1 p.2 with hle | hle
    · have hc : clampId p.1 ≤ clampId p.2 := hmono_id hle
      have hfx : f' p.1 ≤ f' p.2 := hf'_mono hle
      have hgy : g' p.1 ≤ g' p.2 := hg'_mono hle
      have hu_nn : 0 ≤ f' p.1 / g' p.2 := div_nonneg (hf'_bounds p.1).1 (hg'_pos p.2).le
      have huv : f' p.1 / g' p.2 ≤ f' p.2 / g' p.1 := by
        calc f' p.1 / g' p.2 ≤ f' p.2 / g' p.2 :=
              div_le_div_of_nonneg_right hfx (hg'_pos p.2).le
          _ ≤ f' p.2 / g' p.1 :=
              div_le_div_of_nonneg_left (hf'_bounds p.2).1 (hg'_pos p.1) hgy
      have hhh : h p.1 p.2 ≤ h p.2 p.1 := by
        have := mul_exp_sub_ge hu_nn huv
        dsimp only [h]
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hhh) (sub_nonpos.mpr hc)
    · have hc : clampId p.2 ≤ clampId p.1 := hmono_id hle
      have hfx : f' p.2 ≤ f' p.1 := hf'_mono hle
      have hgy : g' p.2 ≤ g' p.1 := hg'_mono hle
      have hu_nn : 0 ≤ f' p.2 / g' p.1 := div_nonneg (hf'_bounds p.2).1 (hg'_pos p.1).le
      have huv : f' p.2 / g' p.1 ≤ f' p.1 / g' p.2 := by
        calc f' p.2 / g' p.1 ≤ f' p.1 / g' p.1 :=
              div_le_div_of_nonneg_right hfx (hg'_pos p.1).le
          _ ≤ f' p.1 / g' p.2 :=
              div_le_div_of_nonneg_left (hf'_bounds p.1).1 (hg'_pos p.2) hgy
      have hhh : h p.2 p.1 ≤ h p.1 p.2 := by
        have := mul_exp_sub_ge hu_nn huv
        dsimp only [h]
        linarith
      exact mul_nonneg (sub_nonneg.mpr hhh) (sub_nonneg.mpr hc)
  let R : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  let δ : ℝ := (f' (1 / 2) - f' (1 / 4)) / g 1
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hf_strict) hg1_pos
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hG_ge_ind : ∀ p, R.indicator (fun _ => δ / 4) p ≤ G p := fun p => by
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp]
      rcases hp with ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩
      have hp1_I : p.1 ∈ I01 := ⟨by linarith, hp1_hi⟩
      have hp2_I : p.2 ∈ I01 := ⟨hp2_lo, by linarith⟩
      have hc1 : clampId p.1 = p.1 := hclampId_eq p.1 hp1_I
      have hc2 : clampId p.2 = p.2 := hclampId_eq p.2 hp2_I
      have hdiff_x : (1 / 4 : ℝ) ≤ clampId p.1 - clampId p.2 := by rw [hc1, hc2]; linarith
      have hf1_ge : f' (1 / 2) ≤ f' p.1 := hf'_mono hp1_lo
      have hf2_le : f' p.2 ≤ f' (1 / 4) := hf'_mono hp2_hi
      have hgy_le_gx : g' p.2 ≤ g' p.1 := hg'_mono (by linarith)
      have hgx_le_g1 : g' p.1 ≤ g 1 := (hg'_bounds p.1).2
      have hgx_pos : 0 < g' p.1 := hg'_pos p.1
      have hgy_pos : 0 < g' p.2 := hg'_pos p.2
      have hu_nn : 0 ≤ f' p.2 / g' p.1 := div_nonneg (hf'_bounds p.2).1 hgx_pos.le
      have hgap : δ ≤ f' p.1 / g' p.2 - f' p.2 / g' p.1 := by
        have h1 : f' p.1 / g' p.1 ≤ f' p.1 / g' p.2 :=
          div_le_div_of_nonneg_left (hf'_bounds p.1).1 hgy_pos hgy_le_gx
        have h2 : δ ≤ (f' p.1 - f' p.2) / g' p.1 := by
          calc δ = (f' (1 / 2) - f' (1 / 4)) / g 1 := rfl
            _ ≤ (f' (1 / 2) - f' (1 / 4)) / g' p.1 :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr hf_strict.le) hgx_pos hgx_le_g1
            _ ≤ (f' p.1 - f' p.2) / g' p.1 :=
                div_le_div_of_nonneg_right (by linarith) hgx_pos.le
        have h3 : (f' p.1 - f' p.2) / g' p.1 = f' p.1 / g' p.1 - f' p.2 / g' p.1 :=
          sub_div _ _ _
        linarith
      have hhh : δ ≤ h p.1 p.2 - h p.2 p.1 :=
        hgap.trans (mul_exp_sub_ge hu_nn (by linarith))
      dsimp only [G]
      calc δ / 4 = δ * (1 / 4) := by ring
        _ ≤ (h p.1 p.2 - h p.2 p.1) * (clampId p.1 - clampId p.2) :=
          mul_le_mul hhh hdiff_x (by norm_num) (by linarith)
    · rw [Set.indicator_of_notMem hp]
      exact hG_nonneg p
  have hind_int : Integrable (R.indicator (fun _ => δ / 4)) (μ.prod μ) :=
    (integrable_const (δ / 4)).indicator hR_meas
  have hmono_G := integral_mono hind_int hG_int hG_ge_ind
  rw [hIG, integral_indicator hR_meas, setIntegral_const] at hmono_G
  dsimp only [R] at hmono_G
  rw [Measure.real, Measure.prod_prod] at hmono_G
  have hμ1 : μ (Set.Icc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    simp only [μ, I01, Measure.restrict_apply measurableSet_Icc,
      Set.Icc_inter_Icc, Real.volume_Icc]
    congr 1
    norm_num
  have hμ2 : μ (Set.Icc (0 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) := by
    simp only [μ, I01, Measure.restrict_apply measurableSet_Icc,
      Set.Icc_inter_Icc, Real.volume_Icc]
    congr 1
    norm_num
  rw [hμ1, hμ2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hmono_G
  linarith
