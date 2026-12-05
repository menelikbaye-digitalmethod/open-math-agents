import OMAStatements.S_mo_462277
import Mathlib
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_462277.main := by
  intro r hr
  let a := r/2
  let h : ℝ≥0∞ := 2⁻¹
  let ν := h • Measure.dirac a + h • Measure.dirac (-a)
  let π := h • Measure.dirac ((0:ℝ),a) + h • Measure.dirac ((0:ℝ),-a)
  have hh : h + h = 1 := ENNReal.inv_two_add_inv_two
  have cost : h * ENNReal.ofReal (a^2) + h * ENNReal.ofReal (a^2) = ENNReal.ofReal (a^2) := by rw [← add_mul, hh, one_mul]
  refine ⟨ν, ⟨?_⟩, ?_, ⟨π, ?_, ?_, ?_⟩, ?_⟩
  · simpa [ν, Measure.add_apply, Measure.smul_apply] using hh
  · simp [ν, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, cost]
  · simp [π, Measure.map_add _ _ measurable_fst, Measure.map_smul, ← add_smul, hh]
  · simp [π, ν, Measure.map_add _ _ measurable_snd, Measure.map_smul]
  · simp [π, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, cost]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _) |>.2
    dsimp [a]; nlinarith [sq_pos_of_pos hr]
  · intro v he
    have ha : -a ≠ a := by dsimp [a]; linarith
    have e := congrArg (fun m : Measure ℝ => m {a}) he
    simp [ν, Measure.map_dirac, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), ha, smul_eq_mul] at e
    by_cases hv : v 0 = a
    · simp [hv] at e
      have : h < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      exact (ne_of_lt this) e.symm
    · rw [Pi.single_eq_of_ne hv] at e
      exact (ENNReal.inv_ne_zero.mpr (by norm_num : (2:ℝ≥0∞) ≠ ⊤)) e.symm
