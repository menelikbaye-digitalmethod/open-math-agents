import OMAStatements.S_mo_420327

open OMA.S_mo_420327

theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold geometricQuotient
  decide +kernel