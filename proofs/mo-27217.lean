import OMAStatements.S_mo_27217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217.main) := by
  intro h
  let E (u v : Fin 2) : ℕ := if u ≤ v then 1 else 0
  let O : Finset (Fin 2) := {0}
  have loop := h 1 E O (by decide) (by decide) (by decide) 0 0 (by decide)
  exact loop.mp (by decide) (by decide)
