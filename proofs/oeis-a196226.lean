import OMAStatements.S_oeis_a196226
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a196226.main) := fun h => absurd (h.1 690 (by decide) ⟨by decide, by decide +kernel⟩) (by decide +kernel)
