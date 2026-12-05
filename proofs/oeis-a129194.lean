import OMAStatements.S_oeis_a129194
open OMA.S_oeis_a129194
theorem OMA.solution : type_of% @OMA.S_oeis_a129194.main := by
  have d (a b : ℤ) (hb : 0 < b) (h : IsCoprime a b) : (((a : ℚ) / b).den : ℚ) = b := by
    exact_mod_cast Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_gcd_eq_one.mp h)
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have : 0 < m := by omega
    rw [show (4 : ℚ) / ((2 * m : ℕ) : ℚ) - 2 / ((2 * m : ℕ) : ℚ) ^ 2 = ((4 * m - 1 : ℤ) : ℚ) / ((2 * m ^ 2 : ℤ) : ℚ) by push_cast; field_simp,
      d (4 * m - 1) (2 * m ^ 2) (by positivity) (.mul_right ⟨-1, 2 * m, by ring⟩ (.pow_right ⟨-1, 4, by ring⟩))]
    norm_num [a, pow_mul] <;> ring
  · rw [show (4 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) - 2 / ((2 * m + 1 : ℕ) : ℚ) ^ 2 = ((8 * m + 2 : ℤ) : ℚ) / (((2 * m + 1) ^ 2 : ℤ) : ℚ) by push_cast; field_simp; ring,
      d (8 * m + 2) ((2 * m + 1) ^ 2) (by positivity) (.pow_right ⟨m, 1 - 4 * m, by ring⟩)]
    norm_num [a, pow_succ, pow_mul] <;> ring
