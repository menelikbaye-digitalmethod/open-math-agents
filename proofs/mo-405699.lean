import OMAStatements.S_mo_405699
import Mathlib

open OMA.S_mo_405699

theorem OMA.solution : type_of% @OMA.S_mo_405699.main := by
  intro x
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
