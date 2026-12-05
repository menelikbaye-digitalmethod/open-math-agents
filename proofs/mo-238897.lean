import OMAStatements.S_mo_238897

open OMA.S_mo_238897 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238897.main) := by
  intro h
  obtain ⟨d,D,e⟩ := h 1 (1/3) (by norm_num)
  have t := congrArg Complex.re (e 1)
  cases d <;> norm_num [numCycles,Equiv.Perm.parts_partition] at t
  linarith
