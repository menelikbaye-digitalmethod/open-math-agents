import OMAStatements.S_mo_459347

-- The two positive summands force different labels at the same target vertex.
theorem OMA.solution : type_of% @OMA.S_mo_459347.main := by
  rintro ⟨y, hy⟩
  exact Bool.noConfusion ((hy 0 (by norm_num)).symm.trans (hy 1 (by norm_num)))
