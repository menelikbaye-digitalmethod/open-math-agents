import OMAStatements.S_mo_379135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379135.main := by
  intro N h2 h68
  interval_cases N <;> norm_num
