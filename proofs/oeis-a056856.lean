import OMAStatements.S_oeis_a056856

open Polynomial OMA.S_oeis_a056856 in
theorem OMA.solution : type_of% @OMA.S_oeis_a056856.main := by
  intro n k _ _
  unfold a056856 a130534
  rw [← comp_C_mul_X_coeff]
  congr 1
  simp only [prod_comp, add_comp, C_comp, X_comp]
