import OMAStatements.S_oeis_a025060

-- The two fixed pairs put the third integer strictly outside the pair.
-- The project credits @justusklocke-cloud with the first solve.
-- The previous proof credits @Raimo33 for its absolute-value construction.
theorem OMA.solution : type_of% @OMA.S_oeis_a025060.main := by
  intro z
  by_cases z < -5
  · exact ⟨1, -2, -2 - z, by grind⟩
  · exact ⟨3, -4, -12 - z, by grind⟩
