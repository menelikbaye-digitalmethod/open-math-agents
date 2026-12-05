import OMAStatements.S_mo_339176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339176.main :=
  fun _ _ h => Nat.ModEq.pow_totient h
