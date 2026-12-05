import OMAStatements.S_mo_271076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271076.main := by
  intro n
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
