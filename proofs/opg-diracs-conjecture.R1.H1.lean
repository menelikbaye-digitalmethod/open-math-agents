import OMAReductions.R_opg_diracs_conjecture_R1

theorem OMA.solution : OMA.R_opg_diracs_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C / 2, fun P hP => ?_⟩
  obtain ⟨p, hp, h⟩ := hC P hP
  refine ⟨p, hp, ?_⟩
  have bound := (Nat.cast_le (α := ℝ)).2 h
  push_cast at bound
  linarith
