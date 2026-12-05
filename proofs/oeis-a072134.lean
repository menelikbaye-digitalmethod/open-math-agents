import OMAStatements.S_oeis_a072134

open OMA.S_oeis_a072134 PowerSeries

private lemma F (n : ℕ) (hn : 3 ≤ n) : a n = 2 * (3 : ℤ) ^ (n / 2) - if n % 2 = 0 then 1 else -1 := by
  have hv : ∀ k, v k = 6 * (3 : ℤ) ^ k - 1 := fun k => by induction k <;> simp [v, pow_succ, *] <;> ring
  have := pow_succ (3 : ℤ) (n / 2 - 1)
  rw [show n / 2 - 1 + 1 = n / 2 by omega] at this
  simp (disch := omega) only [a, if_neg, hv]; split_ifs <;> linarith

private lemma R (n : ℕ) (hn : 5 < n) : a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp (disch := omega) only [F, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show (m + 6) / 2 = m / 2 + 3 by omega, show (m + 5) / 2 = (m + 1) / 2 + 2 by omega,
    show (m + 4) / 2 = m / 2 + 2 by omega, show (m + 3) / 2 = (m + 1) / 2 + 1 by omega]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp (disch := omega) only [if_pos, if_neg] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a072134.main := by
  refine ⟨?_, fun n hn => ?_, R⟩
  · rw [show (1 + X) * (1 - 3 * X ^ 2) * mk a = mk a * (1 + X ^ 1 - X ^ 2 * 3 - X ^ 3 * 3) by ring,
      show (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : ℤ⟦X⟧) =
        3 + X * 8 + X ^ 2 * 2 - X ^ 3 * 11 - X ^ 4 * 9 - X ^ 5 * 3 by ring]
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | _ | _ | _ | m) <;>
      simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X, coeff_C, coeff_mk]
    all_goals try (norm_num [a, v]; done)
    rw [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 6 from rfl]; have := R (m + 6) (by omega); simp at *; linarith
  · rw [F n (by omega)]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * k / 2 = k by omega, if_pos (by omega), show ((2 * k : ℕ) - 1 : ℝ) / 2 = k - 1 / 2 by push_cast; ring,
        Real.rpow_sub (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      field_simp; simp [pow_mul]; ring
    · rw [show (2 * k + 1) / 2 = k by omega, if_neg (by omega), show ((2 * k + 1 : ℕ) - 1 : ℝ) / 2 = k by push_cast; ring,
        Real.rpow_natCast]
      simp [pow_succ, pow_mul]; ring
