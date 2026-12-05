import OMAStatements.S_oeis_a116944

-- The fourth terms of A116944 and A068894 already differ.
theorem OMA.solution : type_of% @OMA.S_oeis_a116944.main := by
  exact ⟨4, by decide, by decide⟩
