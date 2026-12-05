import OMAStatements.S_oeis_a088753
import Mathlib

open OMA.S_oeis_a088753

theorem OMA.solution : type_of% @OMA.S_oeis_a088753.main := by
  intro n h1 h2
  interval_cases n <;> simp [a]
