import OMAStatements.S_oeis_a291502

open OMA.S_oeis_a291502 PowerSeries

private theorem V (n d : ℕ) (hd : 0 < d) :
    val n 1 8 d = min (n : ℤ) (if d ≤ 8 then (if d = 3 ∨ d = 6 then -54 else -55) else -6 * d) := by
  by_cases h : 8 < d
  · have hc : ∀ k : ℕ, 0 < k → k ≤ d → ⌈(k : ℚ) / d⌉ = 1 := fun k hk hkd => Int.ceil_eq_iff.mpr
      ⟨by norm_num; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hkd)⟩
    have := hc 1 one_pos (by omega); have := hc 8 (by norm_num) h.le
    simp_all [val, delta, if_neg (show ¬d ≤ 8 by omega)]
    congr 1; ring
  · interval_cases d <;> norm_num [val, delta]

private theorem A (n : ℕ) : a n = if n = 0 then 0 else if n < 10 then -55 else -6 * (n : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  unfold a uhat
  apply le_antisymm
  · refine (Finset.fold_min_le _).2 (.inr ?_)
    rw [if_neg hn.ne']; split_ifs with h
    · exact ⟨1, by simp; omega, by rw [V n 1 one_pos]; norm_num⟩
    · exact ⟨n, by simp; omega, by rw [V n n hn]; split_ifs <;> omega⟩
  · refine (Finset.le_fold_min _).2 ⟨by split_ifs <;> omega, fun d hd => ?_⟩
    have := Nat.divisor_le hd
    rw [V n d (Nat.pos_of_mem_divisors hd)]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291502.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · simp only [A]; split_ifs <;> omega
  rw [show ((X - 1) ^ 2 : ℤ⟦X⟧) = 1 - X ^ 1 * 2 + X ^ 2 by ring,
    show (X * (-X ^ 10 - 5 * X ^ 9 + 55 * X - 55) : ℤ⟦X⟧) = X ^ 2 * 55 - X ^ 1 * 55 - X ^ 10 * 5 - X ^ 11 by ring]
  simp only [← map_ofNat (C (R := ℤ))]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk, A]
  split_ifs <;> omega
