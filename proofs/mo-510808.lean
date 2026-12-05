import OMAStatements.S_mo_510808

open OMA.S_mo_510808

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_510808.main := by
  intro K _ f p q
  funext i
  fin_cases i <;> simp [cross, grad, hessGrad₂, hessDeriv₂, hess] <;> ring
