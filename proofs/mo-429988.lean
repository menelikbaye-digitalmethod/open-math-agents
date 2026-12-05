import OMAStatements.S_mo_429988
import Mathlib

open OMA.S_mo_429988

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_429988.main := by
  intro k h1 h2
  interval_cases k <;> norm_num
