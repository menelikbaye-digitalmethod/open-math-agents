import OMAStatements.S_oeis_a102091

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102091.main) :=
  fun h => (h 5408 (by decide)).2 ⟨5, rfl⟩ 2 5 (by decide) (Or.inl rfl) ⟨3245, rfl⟩
