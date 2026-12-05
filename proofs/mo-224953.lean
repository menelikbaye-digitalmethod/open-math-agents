import OMAStatements.S_mo_224953

-- The four distinct factors are the counterexample given by the MathOverflow
-- author and used in the first formal proof. Supply the four positive
-- representations together so that Lean checks every numerical condition.
theorem OMA.solution : type_of% @OMA.S_mo_224953.main := by
  intro h
  refine (h.2 19 16 15 17 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1
    ⟨⟨⟨10, 4, ?_, ?_, ?_⟩, ⟨3, 9, ?_, ?_, ?_⟩⟩,
      ⟨⟨8, 7, ?_, ?_, ?_⟩, ⟨9, 2, ?_, ?_, ?_⟩⟩⟩ <;> decide
