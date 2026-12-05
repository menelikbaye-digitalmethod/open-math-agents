import OMAStatements.S_mo_117005

theorem OMA.solution : type_of% @OMA.S_mo_117005.main := by
  intro a
  let k := a / 2
  refine ⟨k + 1, k, 1 - a % 2, 2, 2, 2, le_rfl, le_rfl, le_rfl,
    -1, -1, .inr rfl, .inr rfl, ?_⟩
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  dsimp [k]
  rcases h with h | h <;> rw [h] <;> ring_nf <;> omega
