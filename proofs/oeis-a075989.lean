import OMAStatements.S_oeis_a075989

open OMA.S_oeis_a075989 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a075989.main := by
  intro n hn
  rw [a, card_filter, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hn]
  simp only [Int.fract_div_natCast_eq_div_natCast_mod, Nat.mod_self]
  rw [if_neg (by norm_num), add_zero]
  apply sum_nbij' (n - ·) (n - ·) <;> intro x hx <;> simp at hx ⊢ <;> try omega
  obtain ⟨m, rfl⟩ : ∃ m, n = x + m := ⟨n - x, by omega⟩
  have := Nat.add_mod_add_ite m m x
  have e : (2⁻¹ : ℚ) ≤ (m % x : ℕ) / x ↔ x ≤ m % x + m % x := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hx.1), ← Nat.cast_le (α := ℚ)]; push_cast; constructor <;> intro <;> linarith
  rw [Nat.add_sub_cancel_left, f, Nat.add_mod_left]
  simp only [e]
  push_cast
  rw [add_sub_cancel_right, abs_of_nonneg (by positivity), add_assoc]
  norm_cast
  simp only [Nat.add_mod_left]
  split_ifs at * <;> omega
