import OMAStatements.S_mo_257923

theorem OMA.solution : type_of% @OMA.S_mo_257923.main := by
  intro a
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul, Finset.sum_range_succ]