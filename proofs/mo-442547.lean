import OMAStatements.S_mo_442547

open MeasureTheory
open scoped ENNReal

-- Evaluate the original two-point probability counterexample directly.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442547.main) := by
  intro h
  let Q : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  let : IsProbabilityMeasure Q := ⟨by
    norm_num [Q, Measure.smul_apply, Measure.count_univ]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  have := h (Fin 2) Q 2 0 ![1, 0] ![0, 1] (by norm_num)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    (by intro i; fin_cases i <;> norm_num) Integrable.of_finite
    (by norm_num [Q, Fin.sum_univ_two])
  norm_num [Q, Fin.sum_univ_two, Real.rpow_two] at this
