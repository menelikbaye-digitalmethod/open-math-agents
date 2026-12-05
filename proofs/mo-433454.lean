import OMAStatements.S_mo_433454
import Mathlib
open MeasureTheory Set OMA.S_mo_433454
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433454.main) := by
  intro h
  have hvol : (volume : Measure (ℝ × ℝ)) (Q 1) = 1 := by
    simp [Q, Measure.volume_eq_prod, Real.volume_Ioo]
  letI : IsFiniteMeasure (μ 1) := ⟨by simp [μ, hvol]⟩
  obtain ⟨u, g, _, _, _, hw⟩ := h 1 zero_lt_one (fun _ => 0) (fun _ => 1)
    (by intro t x; rfl) (by intro t x; rfl) MemLp.zero (memLp_const 1)
  have he := hw (fun _ => (1 : ℝ)) (by fun_prop) (by intro t x; rfl)
  simpa [μ, hvol, MeasureTheory.integral_const, measureReal_def] using he
