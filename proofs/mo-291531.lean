import OMAStatements.S_mo_291531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291531.main := by
  intro p hp h3 h200
  interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | decide +kernel
