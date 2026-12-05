import OMAStatements.S_mo_417930
import Mathlib

open OMA.S_mo_417930 in
theorem OMA.solution : type_of% @OMA.S_mo_417930.main := by
  intro N h2 h9
  interval_cases N <;> decide +kernel
