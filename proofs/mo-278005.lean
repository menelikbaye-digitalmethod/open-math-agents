import OMAStatements.S_mo_278005

open OMA.S_mo_278005

theorem OMA.solution : type_of% @OMA.S_mo_278005.main := by
  intro d hd h hh
  have safe (j : ℚ) (hj : 0 ≤ j) (hjd : j ≤ d) :
      1 - h * j ≠ 0 ∧ 1 + h * j ≠ 0 ∧ 1 - h ^ 2 * j ^ 2 ≠ 0 := by
    have hjh : |h * j| < 1 := by
      rw [mul_comm h, abs_mul, abs_of_nonneg hj]
      exact (mul_le_mul_of_nonneg_right hjd (abs_nonneg h)).trans_lt hh
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hjh
    have hm : 1 - h * j ≠ 0 := by linarith
    have hp : 1 + h * j ≠ 0 := by linarith
    exact ⟨hm, hp, (show (1 - h * j) * (1 + h * j) = 1 - h ^ 2 * j ^ 2 by ring) ▸
      mul_ne_zero hm hp⟩
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by simpa using hd) with rfl | rfl | rfl | rfl
  all_goals
    have f1 := safe 1 (by norm_num) (by norm_num)
    norm_num at f1
    obtain ⟨_, _, _⟩ := f1
    have f2 := safe 2 (by norm_num) (by norm_num)
    norm_num at f2
    obtain ⟨_, _, _⟩ := f2
  case' inr.inr.inl | inr.inr.inr =>
    have f3 := safe 3 (by norm_num) (by norm_num)
    norm_num at f3
    obtain ⟨_, _, _⟩ := f3
  case' inr.inr.inr =>
    have f4 := safe 4 (by norm_num) (by norm_num)
    norm_num at f4
    obtain ⟨_, _, _⟩ := f4
  all_goals
    simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton]
    norm_num [Nat.factorial, Finset.Icc, LocallyFiniteOrder.finsetIcc, List.range']
    field_simp
    ring
