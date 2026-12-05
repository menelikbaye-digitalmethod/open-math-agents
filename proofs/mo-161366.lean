import OMAStatements.S_mo_161366

theorem OMA.solution : type_of% @OMA.S_mo_161366.main := by
  intro a b c h
  let t := (2 * c - b) / (2 * (a - b + c))
  have hd : 2 * (a - b + c) ≠ 0 := by positivity
  have ht : 2 * (a - b + c) * t = 2 * c - b := by
    dsimp [t]
    field_simp
  refine ⟨t, ?_⟩
  intro x
  have hs := mul_nonneg (le_of_lt h) (sq_nonneg (x - t))
  have he : (2 * (a - b + c) * t - (2 * c - b)) * (x - t) = 0 := by rw [ht]; ring
  nlinarith [hs, he]