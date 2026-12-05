import OMAStatements.S_mo_205833
import Mathlib

open OMA.S_mo_205833

theorem OMA.solution : type_of% @OMA.S_mo_205833.main := by
  intro a b t ha hab ht0 ht1
  apply Real.log_le_log
  · nlinarith
  · nlinarith
