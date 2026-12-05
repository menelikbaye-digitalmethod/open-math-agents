import OMAStatements.S_mo_412045

theorem OMA.solution : type_of% @OMA.S_mo_412045.main := by
  intro a b c d ha hc n x
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [OMA.S_mo_412045.affcomm, Nat.cast_succ]
    field_simp
    ring
