import OMAStatements.S_oeis_a229159

theorem OMA.solution : type_of% @OMA.S_oeis_a229159.main := fun p hp h2 => by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨2 * k + 1, 2 * k ^ 2 + 2 * k, 2 * k ^ 2 + 2 * k + 1, (2 * k + 1) * (k ^ 2 + k), .inl rfl, ?_⟩
  unfold OMA.S_oeis_a229159.IsIntTriangleWithArea
  grind
