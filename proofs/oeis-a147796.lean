import OMAStatements.S_oeis_a147796

open OMA.S_oeis_a147796 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a147796.main := by
  have h (n : ℕ) : (a n : ℚ) = n * (n - 1) * (n - 2) * (n ^ 3 - 5 * n - 6) / 6 := by
    simp [a, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, Finset.prod_range_succ]
    ring
  refine ⟨?_, fun n hn => ?_⟩
  · rw [show (1 - X : ℚ⟦X⟧) ^ 7 = 1 - C 7 * X + C 21 * X ^ 2 - C 35 * X ^ 3 + C 35 * X ^ 4 - C 21 * X ^ 5 + C 7 * X ^ 6 - X ^ 7 by simp only [map_ofNat]; ring,
      show (2 * X ^ 3 * (3 + 55 * X + X ^ 2 + X ^ 3) : ℚ⟦X⟧) = C 6 * X ^ 3 + C 110 * X ^ 4 + C 2 * X ^ 5 + C 2 * X ^ 6 by simp only [map_ofNat]; ring]
    ext (_|_|_|_|_|_|_|n) <;> simp +arith [mul_add, mul_sub, mul_left_comm _ (C _), coeff_mul_X_pow', h] <;> ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    qify
    simp [h]
    ring
