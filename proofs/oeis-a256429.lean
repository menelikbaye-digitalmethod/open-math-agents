import OMAStatements.S_oeis_a256429

open OMA.S_oeis_a256429 PowerSeries

private theorem balances (k : ℕ) : -20*(st k).rs + 25*(st k).w2 + 15*(st k).w3 + 25*(st k).w4 = 0 ∧
    40*(st k).b - 20*(st k).rs + 40*(st k).w1 + 15*(st k).w2 + 25*(st k).w3 + 15*(st k).w4 = 0 := by
  induction k with
  | zero => norm_num [st, init]
  | succ k ih => simp only [st, step] at *; constructor <;> linarith

private theorem recurrence (n : ℕ) (hn : 3 < n) :
    a n = 3 * a (n - 1) - 4 * a (n - 2) + 7 * a (n - 3) - 5 * a (n - 4) := by
  by_cases h : n < 8
  · interval_cases n <;> norm_num [a, st, init, step]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  simp [a, st, step]
  linarith [(balances k).1]
theorem OMA.solution : type_of% @OMA.S_oeis_a256429.main := by
  refine ⟨recurrence, ?_⟩
  rw [show ((X : PowerSeries ℚ) - 1) * (5*X^3 - 2*X^2 + 2*X - 1) =
      1 - C (3 : ℚ)*X^1 + C (4 : ℚ)*X^2 - C (7 : ℚ)*X^3 + C (5 : ℚ)*X^4 by simp only [map_ofNat]; ring]
  rw [show -(3*(X : PowerSeries ℚ)^2 - 3*X - 1) =
      1 + C (3 : ℚ)*X^1 - C (3 : ℚ)*X^2 by simp only [map_ofNat]; ring]
  simp only [mul_add, mul_sub, mul_one, mul_left_comm (mk a)]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_C, coeff_one, coeff_mul_X_pow', coeff_mk]
  by_cases h : 3 < n
  · simp (disch := omega) only [if_pos, if_neg, add_zero, sub_zero]
    linarith [recurrence n h]
  · interval_cases n <;> norm_num [a, st, init, step]