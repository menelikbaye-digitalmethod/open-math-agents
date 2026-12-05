import OMAStatements.S_oeis_a283205

theorem OMA.solution : type_of% @OMA.S_oeis_a283205.main := by
  intro h n
  obtain ⟨x, y, z, w, _, hn, hxy, hzw⟩ := h n
  exact ⟨x^2 + y^2, z^2 + w^2, ⟨x, y, rfl, hxy⟩,
    ⟨z, w, rfl, hzw⟩, hn.trans (add_assoc _ _ _)⟩
