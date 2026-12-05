import OMAStatements.S_mo_406597
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_406597.main := by
  intro p hp h3 h150
  interval_cases p <;> norm_num at hp <;> decide
