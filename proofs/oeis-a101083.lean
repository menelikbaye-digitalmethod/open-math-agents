import OMAStatements.S_oeis_a101083

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101083.main) := by
  intro h
  have hc := h 0 1 (by decide) (by
    intro m hm₁ hm₂
    have : m = 1 := by omega
    subst m
    decide)
  norm_num [Nat.descFactorial] at hc