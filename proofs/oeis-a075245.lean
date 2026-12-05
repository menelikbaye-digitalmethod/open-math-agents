import OMAStatements.S_oeis_a075245

-- n = 409: (105, 3906, 7987770) beats every triple with x = 103 or 104; nlinarith bounds y, then finite check.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075245.main) := fun h => by
  have ⟨x, y, z, ⟨⟨_, _, _, e⟩, m⟩, p⟩ := h 409 (by decide)
  have := m 105 3906 7987770 (by constructor <;> decide)
  obtain rfl | rfl : x = 103 ∨ x = 104 := by omega
  · have : 14042 < y := by nlinarith
    have : y < 14068 := by nlinarith
    interval_cases y <;> omega
  have : 6076 < y := by nlinarith
  have : y < 6082 := by nlinarith
  interval_cases y <;> omega
