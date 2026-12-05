import OMAStatements.S_mo_75722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75722.main := by
  unfold OMA.S_mo_75722.lhs OMA.S_mo_75722.rhs OMA.S_mo_75722.A
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
