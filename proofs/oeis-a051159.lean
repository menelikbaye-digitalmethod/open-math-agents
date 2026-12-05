import OMAStatements.S_oeis_a051159

open OMA.S_oeis_a051159 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051159.main) := by
  intro h
  have := h.2.1 1 1
  norm_num [T, triangularProduct, U, V, Finset.sum_range_succ, Polynomial.coeff_one] at this
