import OMAReductions.R_Green61_green_61_R1

theorem OMA.solution : OMA.R_Green61_green_61_R1.H2 := fun _ h A s => by
  obtain ⟨a, b, -⟩ := Finset.mem_add.1 (s (Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, h⟩, rfl⟩))
  exact_mod_cast Finset.card_pos.2 ⟨a, b⟩
