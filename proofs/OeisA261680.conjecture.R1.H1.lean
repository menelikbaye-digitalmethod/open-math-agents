import OMAReductions.R_OeisA261680_conjecture_R1

theorem OMA.solution : OMA.R_OeisA261680_conjecture_R1.H1 := by
  intro n hn
  simp at hn
  interval_cases n <;> decide +kernel
