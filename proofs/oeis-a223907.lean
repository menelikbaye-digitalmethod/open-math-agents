import OMAStatements.S_oeis_a223907

open OMA.S_oeis_a223907 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a223907.main := by
  have h (n) : a n = 6 * 2 ^ n + 11 * 3 ^ n + 6 * 4 ^ n + 5 ^ n := by
    simp [a, hatc, Finset.sum_range_succ, Nat.stirlingFirst]
  have g (c r : ℤ) : mk (c * r ^ ·) * ((r : ℤ⟦X⟧) * X - 1) = -(c : ℤ⟦X⟧) := by
    ext (_ | n) <;> simp [mul_sub, ← mul_assoc, ← eq_intCast C, -eq_intCast, coeff_mul_C, pow_succ]
  have e : A = mk (6 * 2 ^ ·) + mk (11 * 3 ^ ·) + mk (6 * 4 ^ ·) + mk (1 * 5 ^ ·) - C 24 := by
    ext (_ | n) <;> simp [A, h, -eq_intCast]
  refine ⟨fun n _ => by simp only [h, pow_add, pow_mul]; ring, ?_⟩
  rw [e, map_ofNat C 24]
  linear_combination (3 * X - 1) * (4 * X - 1) * (5 * X - 1) * g 6 2 + (2 * X - 1) * (4 * X - 1) * (5 * X - 1) * g 11 3 +
    (2 * X - 1) * (3 * X - 1) * (5 * X - 1) * g 6 4 + (2 * X - 1) * (3 * X - 1) * (4 * X - 1) * g 1 5
