import OMAStatements.S_mo_362280

open MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

private noncomputable def mix {α : Type} [MeasurableSpace α] (x y : α) : Measure α :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)

private theorem mix_probability {α : Type} [MeasurableSpace α] (x y : α) :
    IsProbabilityMeasure (mix x y) := by
  constructor
  simp only [mix, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem mix_full {α : Type} [MeasurableSpace α] {x y : α} {s : Set α}
    (hx : x ∈ s) (hy : y ∈ s) : (mix x y).real s = 1 := by
  rw [measureReal_def, mix, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem hx, Measure.dirac_apply_of_mem hy]
  simp only [smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp), ENNReal.toReal_one]

private theorem mix_integral {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (f : α → ℝ) (hx : f x = 0) (hy : f y = 1) :
    Integrable f (mix x y) ∧ (∫ a, f a ∂mix x y) = 1/2 := by
  have h₁ : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have h₂ : Integrable f (Measure.dirac y) := integrable_dirac (by simp)
  refine ⟨(h₁.add_measure h₂).smul_measure (by simp), ?_⟩
  rw [mix, integral_smul_measure, integral_add_measure h₁ h₂]
  norm_num [hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_362280.main := by
  classical
  let M := Matrix (Fin 2) (Fin 2) ℝ
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨hint, hmean⟩ := mix_integral (0 : M) 1 (fun A => ‖A‖) norm_zero norm_one
  refine ⟨2, by decide, mix (0 : M) 1, mix_probability _ _, ?_, hint, 1/4, 1/2,
    by norm_num, by constructor <;> norm_num, ?_⟩
  · apply Measure.ae_smul_measure
    rw [ae_add_measure_iff]
    simp only [ae_dirac_eq, Filter.eventually_pure]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one⟩
  · rw [hmean]
    have hz : (0 : M) ∈ {A : M | (1/4 : ℝ) < |‖A‖ - 1/2|} := by
      change (1/4 : ℝ) < |‖(0 : M)‖ - 1/2|
      rw [norm_zero]
      norm_num
    have ho : (1 : M) ∈ {A : M | (1/4 : ℝ) < |‖A‖ - 1/2|} := by
      change (1/4 : ℝ) < |‖(1 : M)‖ - 1/2|
      rw [norm_one]
      norm_num
    rw [mix_full hz ho]
    norm_num
