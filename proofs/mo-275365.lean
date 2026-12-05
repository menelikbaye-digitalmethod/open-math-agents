import OMAStatements.S_mo_275365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275365.main) := by
  intro h
  specialize h 3 2 (by omega) (by omega)
  norm_num [Finset.sum_range_succ, Nat.choose] at h
