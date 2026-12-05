import OMAStatements.S_mo_303514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303514.main := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
