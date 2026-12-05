import OMAStatements.S_mo_95329

theorem OMA.solution : type_of% @OMA.S_mo_95329.main := by
  intro n σ
  rw [← Subgroup.zpowers_eq_closure σ, Nat.card_zpowers]
