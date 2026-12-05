import OMAStatements.S_oeis_a073503

open OMA.S_oeis_a073503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073503.main) := by
  intro h
  have e : a 49 = 106 := by
    rw [a, show 49 - 1 = Nat.count qualifies 106 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have s : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := h.2 49 (by decide)
  norm_num [e, s] at this
