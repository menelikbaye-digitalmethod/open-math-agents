import OMAStatements.S_mse_2390542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2390542.main) := by
  intro h
  obtain ⟨s, t, u, v, -, hp, _, _, -⟩ := h 1 1 (by decide)
  obtain ⟨_, rfl⟩ : u ≤ 4 ∧ v = 4 - u := by omega
  interval_cases u <;> revert hp <;> decide
