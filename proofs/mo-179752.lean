import OMAStatements.S_mo_179752

open OMA.S_mo_179752



theorem OMA.solution : type_of% @OMA.S_mo_179752.main := by
  constructor
  · norm_num
  constructor
  · unfold whitehead
    decide
  · exact ⟨0, 1, by decide⟩
