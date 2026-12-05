import OMAStatements.S_mo_215719

namespace OMA.P_mo_215719

open MeasureTheory Filter Topology OMA.S_mo_215719

/-- The uniform law on `Bool` (a fair Bernoulli variable). -/
noncomputable def μ : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure μ :=
  ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩

theorem integral_μ (g : Bool → ℝ) : ∫ b, g b ∂μ = (g true + g false) / 2 := by
  rw [μ, integral_add_measure ((Integrable.of_finite (μ := Measure.dirac true)).smul_measure
      (by simp)) ((Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp
  ring

/-- The function `φ(x) = 2 x²`. -/
noncomputable def φ (x : ℝ) : ℝ := 2 * x ^ 2

theorem admissible : Admissible φ := by
  refine ⟨?_, fun x _ => by unfold φ; positivity, ?_, ?_⟩
  · have h : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => (2 : ℝ) • x ^ 2) :=
      (convexOn_pow 2).smul (by norm_num)
    refine h.congr fun x _ => ?_
    simp [φ, smul_eq_mul]
  · have h : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    unfold φ; field_simp
  · have h : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    unfold φ; field_simp

/-- If `X false = 0` and `X true = a ≥ 0`, then `‖X‖_φ = a` under `μ`. -/
theorem norm_bool (X : Bool → ℝ) (a : ℝ) (ha : 0 ≤ a) (ht : X true = a) (hf : X false = 0) :
    orliczNorm φ μ X = a := by
  have hS : {c : ℝ | 0 < c ∧ Integrable (fun ω => φ (|X ω| / c)) μ ∧
      ∫ ω, φ (|X ω| / c) ∂μ ≤ 1} = {c : ℝ | 0 < c ∧ a ≤ c} := by
    ext c
    simp only [Set.mem_ofPred_eq, integral_μ, ht, hf, abs_zero, zero_div, abs_of_nonneg ha]
    constructor
    · rintro ⟨hc, -, h⟩
      refine ⟨hc, ?_⟩
      unfold φ at h
      have h' : (a / c) ^ 2 ≤ 1 := by nlinarith
      have h'' : a / c ≤ 1 := by
        nlinarith [div_nonneg ha hc.le]
      rwa [div_le_one hc] at h''
    · rintro ⟨hc, h⟩
      refine ⟨hc, Integrable.of_finite, ?_⟩
      unfold φ
      have h1 : a / c ≤ 1 := (div_le_one hc).2 h
      have h0 : 0 ≤ a / c := div_nonneg ha hc.le
      nlinarith
  unfold orliczNorm
  rw [hS]
  refine IsGLB.csInf_eq ?_ ⟨a + 1, show 0 < a + 1 ∧ a ≤ a + 1 from ⟨by linarith, by linarith⟩⟩
  refine ⟨fun c hc => hc.2, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : (a + b) / 2 ∈ {c : ℝ | 0 < c ∧ a ≤ c} := ⟨by linarith, by linarith⟩
  have := hb hmem
  linarith

/-- The function `f(z, y) = z y` on `{0,1}²`. -/
noncomputable def f (p : Bool × Bool) : ℝ := if p.1 && p.2 then 1 else 0

theorem joint_le : orliczNorm φ (μ.prod μ) f ≤ 4 / 5 := by
  unfold orliczNorm
  apply csInf_le ⟨0, fun c hc => hc.1.le⟩
  refine ⟨by norm_num, Integrable.of_finite, ?_⟩
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_μ, f]
  simp [φ]
  norm_num

theorem marginal_eq : orliczNorm φ μ (fun y => orliczNorm φ μ (fun z => f (z, y))) = 1 := by
  apply norm_bool _ 1 (by norm_num)
  · exact norm_bool _ 1 (by norm_num) (by simp [f]) (by simp [f])
  · exact norm_bool _ 0 le_rfl (by simp [f]) (by simp [f])

end OMA.P_mo_215719

open MeasureTheory OMA.P_mo_215719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215719.main) := by
  intro h
  have key := h φ admissible Bool Bool μ μ inferInstance inferInstance f (by fun_prop)
    ⟨4 / 5, by norm_num, Integrable.of_finite, by
      rw [integral_prod _ Integrable.of_finite]
      simp only [integral_μ, f]
      simp [φ]
      norm_num⟩
  rw [marginal_eq] at key
  have := joint_le
  linarith
