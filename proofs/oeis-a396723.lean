import OMAStatements.S_oeis_a396723

open OMA.S_oeis_a396723 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a396723.main := by
  have E (n : ℕ) : p n = 1 - ∏ k ∈ Finset.range n, C (-((k : ℚ) + 1)⁻¹) * (X - C ((k : ℚ) + 2)) := by
    symm
    apply Lagrange.eq_interpolate_of_eval_eq
    · simp
    · rw [Nat.card_Icc]
      refine (degree_sub_le _ _).trans_lt (max_lt (degree_one_le.trans_lt (by norm_cast; omega)) ((degree_prod_le _ _).trans_lt ?_))
      simp only [degree_C_mul, degree_X_sub_C, ne_eq, neg_eq_zero, inv_eq_zero, Nat.cast_add_one_ne_zero, not_false_eq_true,
        Finset.sum_const, Finset.card_range, nsmul_one]
      exact_mod_cast n.lt_succ_self
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rcases eq_or_ne i 1 with rfl | h
      · simp [eval_prod]
        rw [sub_eq_zero, eq_comm]
        exact Finset.prod_eq_one fun k _ => by field_simp; ring
      · simp [eval_prod, h]
        exact Finset.prod_eq_zero (i := i - 2) (by simp; omega) (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, E, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X, Finset.prod_range_succ,
    show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
  grind
