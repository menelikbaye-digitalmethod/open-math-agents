import OMAStatements.S_oeis_a124598

theorem OMA.solution : type_of% @OMA.S_oeis_a124598.main := by
  rintro p ⟨_, k, s, hk, hs, _, hp, hprime, hlt⟩
  refine ⟨k, s, hk, hs, ?_⟩
  simpa [List.map_replicate] using And.intro hp.symm (And.intro hprime hlt)
