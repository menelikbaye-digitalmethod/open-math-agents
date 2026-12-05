import OMAStatements.S_mo_455971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455971.main := by
  intro n f g
  first
    | exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    | exact Finset.inner_mul_le_norm_mul_norm Finset.univ f g
