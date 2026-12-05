import OMAStatements.S_arxiv_1909_07513
import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_1909_07513

private lemma quad_bound_helper {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε6 : ε ≤ 1 / 6) (hXmeas : Measurable X)
    (hX1 : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    0 ≤ ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ∧
      ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2 := by
  have hεinv : 6 ≤ ε⁻¹ := by
    have : 6 * ε ≤ 1 := by linarith
    have := div_le_div_of_nonneg_right this hε0.le
    simpa [mul_div_cancel_right₀ _ hε0.ne', one_div] using this
  have hpt : ∀ᵐ ω ∂P, 0 ≤ 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∧
      1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ≤ 9 / 5 * ε ^ 2 := by
    filter_upwards [hX1] with ω hω
    have h6 : 6 ≤ ε⁻¹ * X ω := by nlinarith
    have ha : 5 / 6 * ε⁻¹ ≤ ε⁻¹ * X ω - 1 := by nlinarith
    have hb : 2 / 3 * ε⁻¹ ≤ ε⁻¹ * X ω - 2 := by nlinarith
    have ha0 : 0 < 5 / 6 * ε⁻¹ := by positivity
    have hb0 : 0 < 2 / 3 * ε⁻¹ := by positivity
    have hprod_ge : 5 / 9 * (ε⁻¹) ^ 2 ≤ (ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2) := by nlinarith
    have hprod_pos : 0 < (ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2) := by nlinarith
    refine ⟨div_nonneg zero_le_one hprod_pos.le, ?_⟩
    have h1 : 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ≤ 1 / (5 / 9 * (ε⁻¹) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hprod_ge
    have h2 : 1 / (5 / 9 * (ε⁻¹) ^ 2) = 9 / 5 * ε ^ 2 := by
      field_simp [hε0.ne']
    linarith
  have hmeas_f : Measurable (fun ω => 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2))) :=
    measurable_const.div (((measurable_const.mul hXmeas).sub measurable_const).mul
      ((measurable_const.mul hXmeas).sub measurable_const))
  have hint_f : Integrable (fun ω => 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2))) P := by
    refine Integrable.of_bound hmeas_f.aestronglyMeasurable (9 / 5 * ε ^ 2) ?_
    filter_upwards [hpt] with ω ⟨h0, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  constructor
  · exact integral_nonneg_of_ae (hpt.mono fun _ h => h.1)
  · calc ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P
        ≤ ∫ _ω, 9 / 5 * ε ^ 2 ∂P :=
          integral_mono_ae hint_f (integrable_const _) (hpt.mono fun _ h => h.2)
      _ = 9 / 5 * ε ^ 2 := by simp

private lemma main_proof : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X X' : Ω → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 / 6 → Measurable X → Measurable X' →
    (∀ᵐ ω ∂P, 1 ≤ X ω) → (∀ᵐ ω ∂P, 1 ≤ X' ω) →
    (∫ ω, 1 / X ω ∂P) - (∫ ω, 1 / X' ω ∂P) ≥ 1 / 2 →
    (0 ≤ ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ∧
      ∫ ω, 1 / ((ε⁻¹ * X ω - 1) * (ε⁻¹ * X ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2) ∧
    (0 ≤ ∫ ω, 1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω - 2)) ∂P ∧
      ∫ ω, 1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω - 2)) ∂P ≤ 9 / 5 * ε ^ 2) ∧
    (∫ ω, 1 / (ε⁻¹ * X ω - 2) ∂P) - (∫ ω, 1 / (ε⁻¹ * X' ω - 1) ∂P) ≥ 3 / 10 * ε := by
  intro Ω _ P _ X X' ε hε0 hε6 hXm hX'm hX1 hX'1 hdiff
  refine ⟨quad_bound_helper P X ε hε0 hε6 hXm hX1, quad_bound_helper P X' ε hε0 hε6 hX'm hX'1, ?_⟩
  have hεinv : 6 ≤ ε⁻¹ := by
    have : 6 * ε ≤ 1 := by linarith
    have := div_le_div_of_nonneg_right this hε0.le
    simpa [mul_div_cancel_right₀ _ hε0.ne', one_div] using this
  have hint_invX : Integrable (fun ω => 1 / X ω) P := by
    refine Integrable.of_bound (measurable_const.div hXm).aestronglyMeasurable 1 ?_
    filter_upwards [hX1] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hω (by linarith)
  have hint_invX' : Integrable (fun ω => 1 / X' ω) P := by
    refine Integrable.of_bound (measurable_const.div hX'm).aestronglyMeasurable 1 ?_
    filter_upwards [hX'1] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hω (by linarith)
  have hint_L : Integrable (fun ω => 1 / (ε⁻¹ * X ω - 2)) P := by
    refine Integrable.of_bound
      (measurable_const.div ((measurable_const.mul hXm).sub measurable_const)).aestronglyMeasurable
      (1 / 4 : ℝ) ?_
    filter_upwards [hX1] with ω hω
    have h6 : 6 ≤ ε⁻¹ * X ω := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hint_R : Integrable (fun ω => 1 / (ε⁻¹ * X' ω - 1)) P := by
    refine Integrable.of_bound
      (measurable_const.div ((measurable_const.mul hX'm).sub measurable_const)).aestronglyMeasurable
      (1 / 5 : ℝ) ?_
    filter_upwards [hX'1] with ω hω
    have h6 : 6 ≤ ε⁻¹ * X' ω := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hLB : ε * (∫ ω, 1 / X ω ∂P) ≤ ∫ ω, 1 / (ε⁻¹ * X ω - 2) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_invX.const_mul ε) hint_L ?_
    filter_upwards [hX1] with ω hω
    have h6 : 6 ≤ ε⁻¹ * X ω := by nlinarith
    have heq : ε * (1 / X ω) = 1 / (ε⁻¹ * X ω) := by
      field_simp [hε0.ne', (show X ω ≠ 0 by linarith)]
    rw [heq]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hUB : ∫ ω, 1 / (ε⁻¹ * X' ω - 1) ∂P ≤ ε * (∫ ω, 1 / X' ω ∂P) + 6 / 5 * ε ^ 2 := by
    have hrhs : ε * (∫ ω, 1 / X' ω ∂P) + 6 / 5 * ε ^ 2 =
        ∫ ω, (ε * (1 / X' ω) + 6 / 5 * ε ^ 2) ∂P := by
      rw [integral_add (hint_invX'.const_mul ε) (integrable_const _), integral_const_mul]
      simp
    rw [hrhs]
    refine integral_mono_ae hint_R ((hint_invX'.const_mul ε).add (integrable_const _)) ?_
    filter_upwards [hX'1] with ω hω
    have h6 : 6 ≤ ε⁻¹ * X' ω := by nlinarith
    have hX'ne : X' ω ≠ 0 := by linarith
    have hdiff_pt : 1 / (ε⁻¹ * X' ω - 1) - ε * (1 / X' ω) =
        1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω)) := by
      have h3 : ε * (1 / X' ω) = 1 / (ε⁻¹ * X' ω) := by field_simp [hε0.ne', hX'ne]
      rw [h3]
      set t := ε⁻¹ * X' ω
      have h1 : t - 1 ≠ 0 := by linarith
      have h2 : t ≠ 0 := by linarith
      rw [div_sub_div _ _ h1 h2]
      ring
    have hprod_ge : 5 / 6 * (ε⁻¹) ^ 2 ≤ (ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω) := by
      have ha : 5 / 6 * ε⁻¹ ≤ ε⁻¹ * X' ω - 1 := by nlinarith
      have hb : ε⁻¹ ≤ ε⁻¹ * X' ω := by nlinarith
      nlinarith [show 0 < ε⁻¹ by positivity]
    have hle1 : 1 / ((ε⁻¹ * X' ω - 1) * (ε⁻¹ * X' ω)) ≤ 1 / (5 / 6 * (ε⁻¹) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hprod_ge
    have hle2 : 1 / (5 / 6 * (ε⁻¹) ^ 2) = 6 / 5 * ε ^ 2 := by
      field_simp [hε0.ne']
    linarith
  have hsq : 6 / 5 * ε ^ 2 ≤ 1 / 5 * ε := by nlinarith
  nlinarith

end OMA.S_arxiv_1909_07513

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_07513.main := OMA.S_arxiv_1909_07513.main_proof
