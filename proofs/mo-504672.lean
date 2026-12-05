import OMAStatements.S_mo_504672

theorem OMA.solution : type_of% @OMA.S_mo_504672.main :=
  fun _ _ _ _ X _ _ h => h.card_modEq_card_fixedPoints X
