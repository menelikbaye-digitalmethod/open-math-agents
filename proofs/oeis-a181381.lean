import OMAStatements.S_oeis_a181381
import Mathlib

open OMA.S_oeis_a181381

theorem OMA.solution : type_of% @OMA.S_oeis_a181381.main := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
