import OMAStatements.S_oeis_a127069

open OMA.S_oeis_a127069 PowerSeries

private theorem ha (n : ℕ) : a n = (2 ^ (n - 1) + 1) * (2 * 2 ^ (n - 1) + 1) := by
  have : 0 < 2 ^ 2 ^ (n - 1) - 1 := by have := Nat.one_lt_two_pow (n := 2 ^ (n - 1)) (by positivity); omega
  rw [a, show (2 ^ (n - 1) + 1) * (2 * (2 ^ 2 ^ (n - 1) - 1) * 2 ^ (n - 1) + (2 ^ 2 ^ (n - 1) - 1)) =
    (2 ^ (n - 1) + 1) * (2 * 2 ^ (n - 1) + 1) * (2 ^ 2 ^ (n - 1) - 1) by ring, Nat.mul_div_cancel _ this]

private theorem H (n : ℕ) : (a (n + 1) : ℤ) = (2 ^ n + 1) * (2 * 2 ^ n + 1) := by
  rw [ha]; simp

theorem OMA.solution : type_of% @OMA.S_oeis_a127069.main := by
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [show ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : ℤ⟦X⟧) = 1 - X ^ 1 * 7 + X ^ 2 * 14 - X ^ 3 * 8 by ring,
      show (3 * X ^ 2 * (5 - 20 * X + 16 * X ^ 2) : ℤ⟦X⟧) = X ^ 2 * 15 - X ^ 3 * 60 + X ^ 4 * 48 by ring]
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | _ | _ | m) <;>
      simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    all_goals try (norm_num [H]; done)
    rw [show m + 1 + 1 + 1 + 1 + 1 = m + 5 from rfl]; simp [H]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [H]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [ha, show m + 1 - 1 = m by omega, pow_succ, pow_succ, show 4 = 2 * 2 by rfl, mul_pow,
      show 2 + 3 * (2 ^ m * 2) + 2 ^ m * 2 ^ m * (2 * 2) = 2 * ((2 ^ m + 1) * (2 * 2 ^ m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
