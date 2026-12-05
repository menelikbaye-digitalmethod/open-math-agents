import OMAStatements.S_oeis_a152020
open OMA.S_oeis_a152020
theorem OMA.solution : type_of% @OMA.S_oeis_a152020.main := by
  have d (a b : ℤ) (hb : 0 < b) (h : IsCoprime a b) : (((a : ℚ) / b).den : ℚ) = b := by
    exact_mod_cast Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_gcd_eq_one.mp h)
  intro n hn
  simp only [a]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have : 0 < k := by omega
      have hk : (k : ℚ) ≠ 0 := by positivity
      rw [show (8 : ℚ) / (9 * ((2 * (2 * k) : ℕ) : ℚ) ^ 2) = ((1 : ℤ) : ℚ) / ((18 * k ^ 2 : ℤ) : ℚ) by push_cast; field_simp; try ring,
        show ((((2 * (2 * k) : ℕ) : ℚ) - 2) ^ 3) / ((2 * (2 * k) : ℕ) : ℚ) ^ 2 = (((2 * k - 1) ^ 3 : ℤ) : ℚ) / ((2 * k ^ 2 : ℤ) : ℚ) by push_cast; field_simp; try ring,
        d 1 (18 * k ^ 2) (by positivity) isCoprime_one_left,
        d ((2 * k - 1) ^ 3) (2 * k ^ 2) (by positivity) (.pow_left (.mul_right ⟨-1, k, by ring⟩ (.pow_right ⟨-1, 2, by ring⟩)))]
      push_cast; ring
    · have hk : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      rw [show (8 : ℚ) / (9 * ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2) = ((2 : ℤ) : ℚ) / ((9 * (2 * k + 1) ^ 2 : ℤ) : ℚ) by push_cast; field_simp; try ring,
        show ((((2 * (2 * k + 1) : ℕ) : ℚ) - 2) ^ 3) / ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 = ((16 * k ^ 3 : ℤ) : ℚ) / (((2 * k + 1) ^ 2 : ℤ) : ℚ) by push_cast; field_simp; try ring,
        d 2 (9 * (2 * k + 1) ^ 2) (by positivity) (.mul_right ⟨-4, 1, by ring⟩ (.pow_right ⟨-k, 1, by ring⟩)),
        d (16 * k ^ 3) ((2 * k + 1) ^ 2) (by positivity) (.pow_right ⟨k, -(2 * k - 1) * (4 * k ^ 2 + 1), by ring⟩)]
      push_cast; ring
  · have hm : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    rw [show (8 : ℚ) / (9 * ((2 * m + 1 : ℕ) : ℚ) ^ 2) = ((8 : ℤ) : ℚ) / ((9 * (2 * m + 1) ^ 2 : ℤ) : ℚ) by push_cast; ring,
      show ((((2 * m + 1 : ℕ) : ℚ) - 2) ^ 3) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 = (((2 * m - 1) ^ 3 : ℤ) : ℚ) / (((2 * m + 1) ^ 2 : ℤ) : ℚ) by push_cast; ring,
      d 8 (9 * (2 * m + 1) ^ 2) (by positivity) (.mul_right ⟨-1, 1, by ring⟩ (.pow_right ⟨-m ^ 3, 4 * m ^ 2 - 2 * m + 1, by ring⟩)),
      d ((2 * m - 1) ^ 3) ((2 * m + 1) ^ 2) (by positivity) (IsCoprime.pow ⟨-m - 1, m, by ring⟩)]
    push_cast; ring
