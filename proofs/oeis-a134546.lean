import OMAStatements.S_oeis_a134546

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a134546.main) := by
  intro h
  obtain ⟨p, hp, _, hle⟩ := h 1 1 (by simp) (by simp [Real.one_rpow])
  simpa [OMA.S_oeis_a134546.T, Finset.sum_range_succ] using hp.two_le.trans hle
