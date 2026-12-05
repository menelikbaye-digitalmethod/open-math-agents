import OMAStatements.S_arxiv_1909_08577

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08577.main := by
  intro R _ d D hd h
  dsimp only
  have h1 : D * d * D * d * D = D * d * D := by
    rcases h with h | h
    · calc D * d * D * d * D = D * (d * D * d) * D := by simp only [mul_assoc]
        _ = D * d * D := by rw [h]
    · rw [h, h]
  have h2 : D * d * D * (1 - D * d) * d = D * d * D * d := by
    rw [mul_sub, mul_one, sub_mul, mul_assoc (D * d * D), mul_assoc D d d, hd, mul_zero,
      mul_zero, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (1 - D * d) * (D * d * D) = 0 := by
      rw [sub_mul, one_mul, ← mul_assoc, ← mul_assoc, h1, sub_self]
    calc D * d * D * (1 - D * d) * (D * d * D * (1 - D * d))
      _ = D * d * D * ((1 - D * d) * (D * d * D)) * (1 - D * d) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · calc D * d * D * (1 - D * d) * d * (D * d * D * (1 - D * d))
      _ = D * d * D * d * (D * d * D * (1 - D * d)) := by rw [h2]
      _ = (D * d * D * d * D) * d * D * (1 - D * d) := by simp only [mul_assoc]
      _ = D * d * D * (1 - D * d) := by rw [h1, h1]
  · intro hdd
    calc d * (D * d * D * (1 - D * d)) * d
      _ = (d * D * d) * D * (1 - D * d) * d := by simp only [mul_assoc]
      _ = d * D * (1 - D * d) * d := by rw [hdd]
      _ = d * D * d - d * D * (D * (d * d)) := by
            rw [mul_sub, mul_one, sub_mul, mul_assoc (d * D), mul_assoc D d d]
      _ = d := by rw [hdd, hd, mul_zero, mul_zero, sub_zero]
  · intro hD hDD
    rw [hDD, mul_sub, mul_one, ← mul_assoc, hD, zero_mul, sub_zero]
