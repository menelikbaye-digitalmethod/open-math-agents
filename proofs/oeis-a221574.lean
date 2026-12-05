import OMAStatements.S_oeis_a221574

open OMA.S_oeis_a221574 Finset

def c (n y : ℕ) : ℕ := ∑ x ∈ range (n + 1), if x = y + 1 ∨ y = x + 1 then 0 else 1

lemma g (n y : ℕ) : c n y = n + 1 - (if y < n then 1 else 0) - if 0 < y ∧ y ≤ n + 1 then 1 else 0 := by
  induction n <;> simp_all [c, sum_range_succ] <;> grind

lemma e (n : ℕ) : a n = ∑ y ∈ range (n + 1), c n y * c n y := by
  simp only [a, card_filter, c, sum_product, sum_mul_sum]
  rw [sum_comm]
  congr! 3
  grind

lemma p (m : ℕ) : a (m + 1) = m ^ 3 + 2 * (m + 1) ^ 2 := by
  rw [e, sum_range_succ, sum_range_succ', sum_const_nat (m := m * m) fun i hi => ?_] <;> simp_all [g, le_of_lt]
  ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a221574.main := by
  constructor
  · rintro (_|_|_|_|_|k) h <;> simp [p] at * <;> ring
  · rw [show (1 - X : ℚ⟦X⟧) ^ 4 = 1 - 4 • X + 6 • X ^ 2 - 4 • X ^ 3 + X ^ 4 by ring,
      show (X : ℚ⟦X⟧) * (2 + X) * (1 + X ^ 2) = 2 • X + X ^ 2 + 2 • X ^ 3 + X ^ 4 by ring]
    ext (_|_|_|_|_|k) <;> simp [-nsmul_eq_mul, mul_sub, mul_add, mul_smul_comm, coeff_mul_X_pow', coeff_X, p] <;> ring
