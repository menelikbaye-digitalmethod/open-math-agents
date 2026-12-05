import OMAReductions.R_OeisA261627_conjecture_2_R1

theorem OMA.solution : OMA.R_OeisA261627_conjecture_2_R1.H1 := by
  intro n hn
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
