import OMAStatements.S_oeis_a341757

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341757.main) := by
  intro h
  obtain ⟨bound, _, h9⟩ := h 2 (by decide)
  have h6 := (h 1 (by decide)).2.2
  norm_num [Nat.ofDigits, List.replicate] at h6 h9 bound
  norm_num [h6, h9] at bound
