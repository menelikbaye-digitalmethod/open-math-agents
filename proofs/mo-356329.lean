import OMAStatements.S_mo_356329

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d hab hbc hcd
  constructor <;> nlinarith
