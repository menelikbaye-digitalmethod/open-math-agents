import OMAStatements.S_oeis_a166588

open OMA.S_oeis_a166588

theorem OMA.solution : type_of% @OMA.S_oeis_a166588.main := by
  intro n h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rcases Nat.even_or_odd' m with ⟨j, rfl|rfl⟩ <;> simp [a, b, Finset.sum_range_succ]
  · have := Nat.eq_of_mul_eq_mul_left j.succ_pos (show (j + 1) * ((j + 2) * catalan (j + 1)) = (j + 1) * (2 * (2 * j + 1) * catalan j) by
      rw [succ_mul_catalan_eq_centralBinom, Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom]; ring)
    zify at this
    linear_combination -2 * this
  · ring
