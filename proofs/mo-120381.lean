import OMAStatements.S_mo_120381
import Mathlib

open OMA.S_mo_120381

theorem OMA.solution : type_of% @OMA.S_mo_120381.main := by
  intro N M
  simp [Fintype.card_sum, pow_mul]
