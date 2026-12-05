import OMAStatements.S_oeis_a290744

open PowerSeries OMA.S_oeis_a290744 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290744.main := by
  have s (n : ℕ) : a (n + 5) = a n + 4 * n + 10 := by
    simp [a, Nat.choose]
    linarith [Int.emod_add_ediv_mul n 5]
  constructor
  · rw [show ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℚ⟦X⟧) = 1 - X - X + X^2 - X^5 + X^6 + X^6 - X^7 by ring]
    ext (_|_|_|_|_|_|_|_|m) <;> simp [mul_add, mul_sub, b, s, coeff_X, coeff_mul_X_pow', ← map_ofNat C] <;> simp [a, Nat.choose] <;> ring
  · intro n hn
    rw [← Nat.sub_add_cancel hn]
    simp [s]
    ring
