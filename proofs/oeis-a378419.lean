import OMAStatements.S_oeis_a378419

theorem OMA.solution : type_of% @OMA.S_oeis_a378419.main := by
  intro n hn
  simp [OMA.S_oeis_a378419.a]
  omega
