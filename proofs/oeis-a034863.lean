import OMAStatements.S_oeis_a034863
-- Credit: @uchiha-asha

theorem OMA.solution : type_of% @OMA.S_oeis_a034863.main := by
  rintro (_|_|_|_|_|_|k) h <;> simp_all [S_oeis_a034863.a, Nat.factorial_succ]
  ring
