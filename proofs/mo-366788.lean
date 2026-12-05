import OMAStatements.S_mo_366788
import Mathlib

open OMA.S_mo_366788

theorem OMA.solution : type_of% @OMA.S_mo_366788.main := by
  intro i j k x hx
  unfold blockSwap
  split_ifs <;> omega
