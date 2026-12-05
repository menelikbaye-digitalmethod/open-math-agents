import OMAStatements.S_mo_437201

theorem OMA.solution : type_of% @OMA.S_mo_437201.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨hx, _⟩
      exact hx
    · intro hx
      simp [hx]
  · intro x y u v
    constructor
    · rintro ⟨hu, hmul⟩
      rw [hu, mul_zero, zero_add, mul_eq_zero] at hmul
      rcases hmul with hx | hv
      · exact Or.inl ⟨hu, hx⟩
      · exact Or.inr ⟨hu, hv⟩
    · rintro (⟨hu, hx⟩ | ⟨hu, hv⟩)
      · simp [hu, hx]
      · simp [hu, hv]
