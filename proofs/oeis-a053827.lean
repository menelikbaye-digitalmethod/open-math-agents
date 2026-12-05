import OMAStatements.S_oeis_a053827

/-!
Original solution: @agchua. Shorter version of the same argument: a(n) = n % 6 + a(n / 6), so by
induction on m, a(6^m + j) = 1 + a(j) for j < 6^m. Take K = n, since n < 6^n.
-/

open OMA.S_oeis_a053827 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053827.main := by
  have s (n : ℕ) : a n = n % 6 + a (n / 6) := by
    rcases n.eq_zero_or_pos with rfl | h
    · rfl
    simp [a, Nat.digits_def' (by norm_num : 1 < 6) h]
  have t (m : ℕ) : ∀ j < 6 ^ m, a (6 ^ m + j) = 1 + a j := by
    induction m with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              simp [a]
    | succ m ih =>
      intro j hj
      rw [pow_succ] at *
      rw [s, s j, show (6 ^ m * 6 + j) / 6 = 6 ^ m + j / 6 by omega, ih _ (by omega)]
      omega
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have := (Nat.lt_pow_self (by norm_num : 1 < 6) : n < 6 ^ n).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨by omega, t k _ (by omega)⟩
