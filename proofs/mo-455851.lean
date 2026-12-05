import OMAStatements.S_mo_455851

theorem OMA.solution : type_of% @OMA.S_mo_455851.main := by
  intro p a b l g c d h
  simp only [← pow_mul, Nat.mul_comm a l, Nat.mul_comm b l]