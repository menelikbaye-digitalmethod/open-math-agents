import OMAStatements.S_oeis_a046633

open OMA.S_oeis_a046633 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a046633.main := by
  have h n : 31 ∣ 5 ^ (n + 2) + 2 * b n := by
    induction n <;> simp_all [b, pow_succ]; split_ifs at * <;> omega
  have r m : (a (m + 4) : ℤ) - 5 * a (m + 3) - a (m + 1) + 5 * a m = 0 := by
    have := h m; simp only [a, b, pow_succ] at *; split_ifs at * <;> omega
  constructor
  · rintro (_|_|_|_|m) h <;> simp at * <;> linarith [r m]
  rw [show denominator = 1 - C 5 * X - X ^ 3 + C 5 * X ^ 4 by rw [denominator]; ring, numerator, generating]
  ext (_|_|_|_|n) <;> simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul']
  iterate 4 norm_num [a, b]
  exact_mod_cast r n
