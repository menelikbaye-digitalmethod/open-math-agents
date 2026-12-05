import OMAStatements.S_mo_233808

theorem OMA.solution : type_of% @OMA.S_mo_233808.main := by
  constructor
  · exact (analyticOnNhd_fst.analyticOn.pow 2).add (analyticOnNhd_snd.analyticOn.pow 2)
  · ext ⟨x, y⟩
    simp [sq, mul_self_add_mul_self_eq_zero, Prod.ext_iff]
