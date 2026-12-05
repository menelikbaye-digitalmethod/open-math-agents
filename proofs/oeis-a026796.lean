import OMAStatements.S_oeis_a026796

-- a 4 = 0 (a part 3 leaves sum 1 for parts that are all at least 3) but b 0 is positive (empty partition).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a026796.main) := fun h =>
  @Fintype.card_ne_zero _ _ ⟨⟨default, rfl⟩⟩ ((h 0).symm.trans (@Fintype.card_eq_zero _ _ ⟨fun ⟨p, g, q⟩ => by
    have := p.3
    obtain ⟨⟨_ | _⟩, _⟩ := Multiset.exists_cons_of_mem g <;> simp_all <;> omega⟩))
