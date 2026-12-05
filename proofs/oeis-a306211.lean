import OMAStatements.S_oeis_a306211
-- Credit: @uchiha-asha

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306211.main) := fun ⟨a, b⟩ =>
  (b 6 (by omega)).elim fun n h => absurd (a n 6 h) (by omega)
