import OMAStatements.S_oeis_a046921

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046921.main) := fun h => by
  obtain ⟨p, a, hp, h⟩ := h 2888
  have : a < 54 := by nlinarith
  obtain rfl : p = 5777 - 2 * a ^ 2 := by omega
  interval_cases a <;> norm_num at hp
