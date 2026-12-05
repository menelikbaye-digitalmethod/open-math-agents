import OMAStatements.S_mo_294241

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  intro a b c u v x y t ht hl hq
  constructor
  · have h := mul_nonneg ht hl
    nlinarith
  · have h := mul_nonneg (sq_nonneg t) hq
    nlinarith