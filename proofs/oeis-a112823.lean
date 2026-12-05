import OMAStatements.S_oeis_a112823

theorem OMA.solution : type_of% @OMA.S_oeis_a112823.main := by
  intro h N hN ⟨n, hn⟩
  obtain ⟨m, ⟨_, hm, q, hq, hmq⟩, _⟩ := h n (by omega)
  exact ⟨m, q, hm, hq, by omega⟩
