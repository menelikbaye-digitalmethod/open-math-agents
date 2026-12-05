import OMAStatements.S_mo_53109

theorem OMA.solution : type_of% @OMA.S_mo_53109.main := by
  intro t
  constructor
  · ring
  · have hd : 0 < t^2 + t/3 + 1/9 := by nlinarith [sq_nonneg (t + 1/6)]
    apply (eq_div_iff (pow_ne_zero 3 (ne_of_gt hd))).2
    ring