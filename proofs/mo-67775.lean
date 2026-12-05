import OMAStatements.S_mo_67775

-- Moment curve u i = (1, i, i^2), i < 6: general position and the zero 6x6 determinant are both checked by decide.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67775.main) := fun h =>
  h (fun i j => i ^ j.1) (fun _ _ _ => by decide +revert) (by decide +kernel)
