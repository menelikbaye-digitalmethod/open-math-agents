import OMAReductions.R_oeis_a273003_R1

-- Credit: @RiverMint78

theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  refine ⟨16, ?_, ?_⟩
  · decide
  · unfold OMA.S_oeis_a273003.IsDescendingDigits
    decide
