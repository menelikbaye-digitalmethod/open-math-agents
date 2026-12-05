import OMAStatements.S_mo_372258
import Mathlib

open OMA.S_mo_372258 in
theorem OMA.solution : type_of% @OMA.S_mo_372258.main := by
  constructor
  · intro n h2 h40
    interval_cases n <;> decide +kernel
  · decide +kernel
