import OMAStatements.S_mo_228710

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_228710.main := by
  simp only [List.forall_mem_cons]
  decide +kernel
