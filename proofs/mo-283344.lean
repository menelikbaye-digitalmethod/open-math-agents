import OMAStatements.S_mo_283344

-- Empty counterexample: with n = d = 0 every premise is vacuous, and the strict conclusion becomes r < r.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := fun ⟨h, _⟩ =>
  (h 0 0 0 0 0 0 0 0 0 nofun (fun _ _ _ => funext nofun) (fun _ _ _ => funext nofun) nofun nofun nofun).false
