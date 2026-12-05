import OMAStatements.S_mo_150238
import Mathlib

open OMA.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  constructor
  · intro t
    refine ⟨?_, ?_, rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro b
    refine ⟨|b| + 1, by positivity, ?_⟩
    change -(|b| + 1) < b
    linarith [neg_abs_le b]