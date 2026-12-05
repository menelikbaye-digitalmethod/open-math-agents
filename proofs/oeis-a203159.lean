import OMAStatements.S_oeis_a203159
import Mathlib
open OMA.S_oeis_a203159 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203159.main := by
  intro n hn
  have h : n = n - 3 + 3 := by omega
  rw [h]
  simp [a, products]
  ring
