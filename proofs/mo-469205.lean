import OMAStatements.S_mo_469205
import Mathlib
open MeasureTheory UniformSpace OMA.S_mo_469205

theorem OMA.solution : type_of% @OMA.S_mo_469205.main := by
  intro α _ E F _ _ _ _ μ T f x h
  obtain ⟨hi, hx⟩ := h
  constructor
  · simpa only [ContinuousLinearMap.completion_apply_coe] using T.completion.integrable_comp hi
  · have he := T.completion.integral_comp_comm hi
    rw [hx] at he
    simpa only [ContinuousLinearMap.completion_apply_coe] using he
