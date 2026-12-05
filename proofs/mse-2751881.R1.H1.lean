import OMAReductions.R_mse_2751881_R1

theorem OMA.solution : OMA.R_mse_2751881_R1.H1 := by
  rintro n ⟨h, m, rfl, hm⟩
  obtain ⟨x, y, rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hm
  use h + 3*x, h - 3*x, h + 3*y, h - 3*y
  simp
  ring
