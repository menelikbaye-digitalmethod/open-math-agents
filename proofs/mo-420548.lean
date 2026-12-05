import OMAStatements.S_mo_420548

/-!
Proof of `mo-420548`: finite verification of the degree-7 monodromy permutations
and their realization by invertible `3 × 3` matrices over `ZMod 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · intro k hk
    fin_cases k
    · exact absurd rfl hk
    all_goals decide
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨2, rfl⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases i <;> fin_cases j <;> decide
  · rw [Matrix.det_fin_three]; decide
  · rw [Matrix.det_fin_three]; decide
  · rw [Matrix.det_fin_three]; decide
