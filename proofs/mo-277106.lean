import OMAStatements.S_mo_277106

open Matrix OMA.S_mo_277106

theorem OMA.solution : type_of% @OMA.S_mo_277106.main := by
  refine ⟨Matrix.of ![![x 0 + x 1, x 4 + x 5], ![-(x 6 + x 7), x 2 + x 3]], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, 1, .inl rfl⟩
    · exact ⟨4, 5, .inl rfl⟩
    · exact ⟨6, 7, .inr rfl⟩
    · exact ⟨2, 3, .inl rfl⟩
  · rw [Matrix.det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    ring
