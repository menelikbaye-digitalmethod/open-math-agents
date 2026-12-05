import OMAStatements.S_mo_121390

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hbi
    obtain ⟨j, hcij, hxj⟩ := (hx i).mpr hbi
    refine ⟨j, hcij, ?_⟩
    intro k hbk
    cases hckj : C k j
    · rfl
    · have hbt : b k = true := (hx k).mp ⟨j, hckj, hxj⟩
      rw [hbk] at hbt
      exact Bool.noConfusion hbt
  · intro h
    refine ⟨fun j => decide (∀ k, b k = false → C k j = false), ?_⟩
    intro i
    constructor
    · rintro ⟨j, hcij, hxj⟩
      have hfor : ∀ k, b k = false → C k j = false := of_decide_eq_true hxj
      cases hbi : b i
      · have hcf : C i j = false := hfor i hbi
        rw [hcij] at hcf
        exact Bool.noConfusion hcf
      · rfl
    · intro hbi
      obtain ⟨j, hcij, hfor⟩ := h i hbi
      exact ⟨j, hcij, decide_eq_true hfor⟩
