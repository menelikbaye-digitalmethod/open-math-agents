import OMAStatements.S_oeis_a194271

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a194271.main := by
  intro k hk hb
  have hk5 : k ≤ 5 := by
    by_contra h
    push_neg at h
    have h64 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    norm_num at h64
    omega
  interval_cases k <;> decide
