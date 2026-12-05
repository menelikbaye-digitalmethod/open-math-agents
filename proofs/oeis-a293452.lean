import OMAStatements.S_oeis_a293452

-- At width one the empty move list completes the initial configuration, contradicting the proposed length.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293452.main) := fun h => absurd ((h 1 le_rfl 0).mp ⟨[], fun j => by fin_cases j <;> decide, rfl⟩) (by decide)
