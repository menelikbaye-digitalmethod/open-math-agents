import OMAStatements.S_oeis_a272170

theorem T (n : ℕ) (h : 3 ≤ n) : ∃ j, 2 * 2 ^ j ≤ Nat.fib n ∧ Nat.fib n < 4 * 2 ^ j ∧
    OMA.S_oeis_a272170.a n = if 3 * 2 ^ j ≤ Nat.fib n then 1 else 0 := by
  have h : 2 ≤ Nat.fib n := Nat.fib_mono h
  have := Nat.pow_log_le_self 2 (by omega : Nat.fib n ≠ 0)
  have := Nat.lt_pow_succ_log_self one_lt_two (Nat.fib n)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 (Nat.log_pos one_lt_two h)
  simp [OMA.S_oeis_a272170.a, hj, pow_succ] at *
  refine ⟨j, by omega, by omega, ?_⟩
  split_ifs <;> [rw [Nat.div_eq_of_lt_le (k := 3)]; rw [Nat.div_eq_of_lt_le (k := 2)]] <;> omega

theorem R {A B a b : ℕ} (_ : 2 * 2 ^ a ≤ A) (_ : A < 4 * 2 ^ a)
    (_ : 2 * 2 ^ b ≤ B) (_ : B < 4 * 2 ^ b) (_ : A ≤ B) (_ : B ≤ 2 * A) : b = a ∨ b = a + 1 := by
  have : 2 ^ b < 2 ^ (a + 2) ∧ 2 ^ a < 2 ^ (b + 1) := by simp only [pow_succ]; omega
  simp [Nat.pow_lt_pow_iff_right] at this
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a272170.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := Nat.fib_pos.2 (by omega : 0 < m + 1)
  have := @Nat.fib_le_fib_succ m
  obtain ⟨i, a, b, c⟩ := T (m + 3) (by omega)
  obtain ⟨j, d, e, f⟩ := T (m + 3 + 1) (by omega)
  obtain ⟨k, g, h, l⟩ := T (m + 3 + 2) (by omega)
  simp only [Nat.fib_add_two] at *
  rcases R a b d e (by omega) (by omega) with rfl | rfl <;> rcases R d e g h (by omega) (by omega) with rfl | rfl <;>
    (try simp only [pow_succ] at *) <;> split_ifs at c f l <;> omega
