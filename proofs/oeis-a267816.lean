import OMAStatements.S_oeis_a267816

open OMA.S_oeis_a267816 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a267816.main := by
  have S : ∀ t x, state t x = if t = 0 then (if x = 0 then true else false) else (if x = -1 then false else true) := by
    intro t; induction t with
    | zero => simp [state]
    | succ t ih => intro x; simp only [state, eca, ih]; push_cast; split_ifs <;> first | rfl | (exfalso; omega)
  have F : ∀ n, 1 ≤ n → (a n : ℚ) = 2 ^ (2 * n + 1) - 1 - 2 ^ (n + 1) := fun n hn => by
    have T := sum_range_reflect (fun k => (2 : ℚ) ^ k) (2 * n + 1)
    simp only [Nat.add_sub_cancel] at T
    simp only [a, S]; push_cast
    rw [sum_congr rfl (g := fun k => (2 : ℚ) ^ (2 * n - k) - (if k = n - 1 then 2 ^ (2 * n - k) else 0)), sum_sub_distrib, sum_ite_eq', if_pos (by simp <;> omega), T, geom_sum_eq (by norm_num), show 2 * n - (n - 1) = n + 1 by omega]
    · norm_num
    intro k _
    split_ifs <;> first | (exfalso; omega) | contradiction | simp
  have R : ∀ n, 3 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := fun n hn => by
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
    have h : (a (p + 4) : ℚ) = 7 * a (p + 3) - 14 * a (p + 2) + 8 * a (p + 1) := by
      rw [F _ (by omega), F _ (by omega), F _ (by omega), F _ (by omega)]; ring
    simp; exact_mod_cast h
  refine ⟨R, ?_⟩
  ext n
  rw [show ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℤ) = 1 - 7 • X ^ 1 - 8 • X ^ 3 + 14 • X ^ 2 by simp only [nsmul_eq_mul]; push_cast; ring,
    show (1 - 4 * X + 16 * X ^ 2 - 16 * X ^ 3 : PowerSeries ℤ) = 1 - 4 • X ^ 1 - 16 • X ^ 3 + 16 • X ^ 2 by simp only [nsmul_eq_mul]; push_cast; ring]
  simp only [mul_sub, mul_add, mul_one, mul_smul_comm, map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
  rcases n with _|_|_|_|n
  any_goals decide
  have := R (n + 4) (by omega)
  simp at this ⊢; linarith
