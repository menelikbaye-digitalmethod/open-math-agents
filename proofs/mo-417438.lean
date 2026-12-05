import OMAStatements.S_mo_417438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417438.main := by
  intro T _ f h x
  exact has_pointwise_sum_fourier_series_of_summable h x
