import OMAStatements.S_mo_347601

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  intro a b x t _
  constructor
  · intro h
    have h2 : (b - a / x - t) * (b - t) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> ring
