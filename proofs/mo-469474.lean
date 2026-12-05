import OMAStatements.S_mo_469474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469474.main := by
  intro p hp h
  haveI := Fact.mk hp
  exact Nat.Prime.sq_add_sq (by omega)
