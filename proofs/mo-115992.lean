import OMAStatements.S_mo_115992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by simp)]
    rw [intervalIntegral.integral_const_mul]
    simp [integral_id]
    ring
  · intro x h0 h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1/2)]
  · norm_num [abs_of_neg]
