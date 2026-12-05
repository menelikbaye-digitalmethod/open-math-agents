import OMAStatements.S_oeis_a079063

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Real Filter OMA.S_oeis_a079063
noncomputable def f (n : ℕ) : ℝ := √(Nat.nth Nat.Prime n)
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079063.main) := by
  rintro ⟨N, h⟩
  have l (m t : ℕ) (hm : N < m) (ht : (3 * m) ^ 2 ≤ t) : f (t + m) ≤ f t + 1 :=
    not_lt.1 fun g => Nat.notMem_of_lt_sInf (show m < a t from by
      have := h t (by nlinarith)
      have := Real.le_sqrt_of_sq_le (show (3 * m : ℝ) ^ 2 ≤ t from by exact_mod_cast ht)
      have : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      exact_mod_cast (by linarith : (m : ℝ) < a t)) (lt_sub_iff_add_lt'.2 g)
  have c (m) (hm : N < m) (i : ℕ) : f ((3 * m) ^ 2 + i * m) ≤ f ((3 * m) ^ 2) + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := l m ((3 * m) ^ 2 + i * m) hm (by omega)
      rw [add_one_mul, ← add_assoc]; push_cast; linarith
  have d (j : ℕ) : f ((3 * (N + 1 + j)) ^ 2) ≤ f ((3 * (N + 1)) ^ 2) + 27 * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := c (N + 1 + j) (by omega) 27
      have : f ((3 * (N + 1 + (j + 1))) ^ 2) ≤ f ((3 * (N + 1 + j)) ^ 2 + 27 * (N + 1 + j)) :=
        Real.sqrt_le_sqrt (Nat.cast_le.2 (Nat.nth_monotone Nat.infinite_setOfPred_prime (by nlinarith)))
      push_cast at *; linarith
  have e : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / 784 := by
    filter_upwards [Chebyshev.eventually_primeCounting_le one_pos, (tendsto_log_atTop.const_div_atTop (log 4 + 1)).eventually_lt_const (show (0 : ℝ) < 1 / 784 by norm_num), eventually_gt_atTop 0] with x a b c
    rw [mul_div_right_comm] at a; nlinarith
  obtain ⟨K, k⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually e)
  obtain ⟨J, j⟩ := exists_nat_gt (f ((3 * (N + 1)) ^ 2))
  obtain ⟨m, hm, y⟩ : ∃ m : ℕ, K < m ∧ f ((3 * m) ^ 2) ≤ 28 * m :=
    ⟨N + 1 + (K + J), by omega, by have := d (K + J); push_cast at *; linarith [show (0 : ℝ) ≤ K by positivity, show (0 : ℝ) ≤ N by positivity]⟩
  have q := Nat.add_two_le_nth_prime ((3 * m) ^ 2)
  have z := k _ (show K ≤ Nat.nth Nat.Prime ((3 * m) ^ 2) by nlinarith)
  have u : (((3 * m) ^ 2 : ℕ) : ℝ) ≤ Nat.primeCounting (Nat.nth Nat.Prime ((3 * m) ^ 2)) := Nat.cast_le.2 ((Nat.primeCounting'_nth_eq ((3 * m) ^ 2)).symm.le.trans (Nat.monotone_primeCounting' (Nat.le_succ _)))
  have v := (Real.sqrt_le_iff.1 y).2
  have : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  rw [Nat.floor_natCast] at z
  push_cast at *
  nlinarith
