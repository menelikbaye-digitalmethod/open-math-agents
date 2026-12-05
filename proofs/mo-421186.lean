import OMAStatements.S_mo_421186

open OMA.S_mo_421186

theorem OMA.solution : type_of% @OMA.S_mo_421186.main := by
  unfold records evenInputs leastPrime
  constructor <;> decide +kernel