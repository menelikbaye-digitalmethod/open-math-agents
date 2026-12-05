import OMAStatements.S_mo_365299

theorem OMA.solution : type_of% @OMA.S_mo_365299.main := by
  intro a b c d hu hv
  have h : (a * a + b * b) * (c * c + d * d) = 1 := by
    nlinarith [hu, hv]
  nlinarith [hu, hv, h]
