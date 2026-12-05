import OMAStatements.S_mo_251867

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251867.main) := by
  intro h
  exact ((h 1 0 ⊥ ⊥ 0 0 ⟨⟨@.equivOfIsEmpty _ _ ⟨(·.2.elim0)⟩ _, fun {x} ↦ x.2.elim0⟩⟩).1.some 0).elim0
