import OMAStatements.S_mo_203728

open OMA.S_mo_203728

theorem OMA.solution : type_of% @OMA.S_mo_203728.main := by
  intro n h1 h5
  interval_cases n <;> decide +kernel
