import OMAStatements.S_mo_74557

-- Check both relation counts by exhausting the four possible sizes.
theorem OMA.solution : type_of% @OMA.S_mo_74557.main := by
  constructor <;> intro n bound <;> interval_cases n <;> decide +kernel
