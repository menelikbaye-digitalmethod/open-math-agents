import OMAStatements.S_oeis_a069187

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069187.main) := by
  intro h
  obtain ⟨m, -, -, e⟩ := (h 1 (by decide)).1 ⟨1, 1, squarefree_one, rfl, rfl⟩
  have hm := Nat.dvd_one.mp (show m ^ 2 ∣ 1 from ⟨_, e⟩)
  rw [hm] at e
  omega
