import OMAStatements.S_oeis_a090597
theorem OMA.solution : type_of% @OMA.S_oeis_a090597.main := fun _ h => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl
