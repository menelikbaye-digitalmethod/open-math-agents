import OMAStatements.S_oeis_a282794
import Mathlib

open OMA.S_oeis_a282794 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282794.main := by
  intro k hk
  unfold P
  omega
