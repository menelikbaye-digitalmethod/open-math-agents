import OMAStatements.S_oeis_a240567
import Mathlib

open OMA.S_oeis_a240567

theorem OMA.solution : type_of% @OMA.S_oeis_a240567.main := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
