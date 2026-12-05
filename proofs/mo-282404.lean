import OMAStatements.S_mo_282404

theorem OMA.solution : type_of% @OMA.S_mo_282404.main := by
  intro n V w v
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring
