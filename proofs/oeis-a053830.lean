import OMAStatements.S_oeis_a053830

/-!
Original solution: @agchua. Shorter version of the same argument: a(n) = n % 9 + a(n / 9), so by
induction on m, a(9^m + j) = 1 + a(j) for j < 9^m. Take K = n, since n < 9^n.
-/

open OMA.S_oeis_a053830 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053830.main := by
  have s (n : ℕ) : a n = n % 9 + a (n / 9) := by
    rcases n.eq_zero_or_pos with rfl | h
    · rfl
    simp [a, Nat.digits_def' (by norm_num : 1 < 9) h]
  have t (m : ℕ) : ∀ j < 9 ^ m, a (9 ^ m + j) = 1 + a j := by
    induction m with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              simp [a]
    | succ m ih =>
      intro j hj
      rw [pow_succ] at *
      rw [s, s j, show (9 ^ m * 9 + j) / 9 = 9 ^ m + j / 9 by omega, ih _ (by omega)]
      omega
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have := (Nat.lt_pow_self (by norm_num : 1 < 9) : n < 9 ^ n).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨by omega, t k _ (by omega)⟩
