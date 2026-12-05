import OMAStatements.S_mo_464032

-- Original Lean proof: @Raimo33 (PR #9395).

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464032.main) := by
  intro h
  have bad := h 3 ((Equiv.swap 0 2).trans ((Equiv.swap 1 5).trans (Equiv.swap 4 6)))
  revert bad
  decide
