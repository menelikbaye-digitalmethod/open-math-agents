import OMAStatements.S_mo_260058

theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  intro n k B u v
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
