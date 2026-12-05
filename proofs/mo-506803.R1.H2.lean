import OMAReductions.R_mo_506803_R1

-- The Tomita–Couto family has an integral solution with D = 1.
theorem OMA.solution : OMA.R_mo_506803_R1.H2 := by
  rintro n _ _ _ ⟨p, q, hn⟩
  refine ⟨p + q, p - q, 2 * p, 1, by decide, ?_⟩
  rw [hn]
  ring
