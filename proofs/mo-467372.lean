import OMAStatements.S_mo_467372

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_467372.main := by
  intro T b
  constructor
  · intro j k f a
    exact T.map_comp a.op f.op
  · intro Y d hd
    refine ⟨d b (𝟙 b), ?_, ?_⟩
    · intro j f
      simpa using (hd b j (𝟙 b) f).symm
    · intro h hh
      simpa using hh b (𝟙 b)
