import OMAStatements.S_oeis_a257905

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257905.main) := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 2) ((h 3 0).1.1 (by decide))
