import OMAStatements.S_oeis_a267815

open OMA.S_oeis_a267815 PowerSeries Finset

private theorem eca221 (l c r : Bool) : eca 221 l c r = (c || !r) := by
  cases l <;> cases c <;> cases r <;> rfl

private theorem state_succ (n : ℕ) (x : ℤ) : state (n + 1) x = decide (x ≠ -1) := by
  induction n generalizing x with
  | zero =>
    simp only [state, eca221]
    by_cases h : x = -1 <;> simp [h]
    omega
  | succ n ih =>
    rw [state.eq_2, eca221, ih x, ih (x + 1)]
    by_cases h : x = -1 <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a267815.main := by
  have F (n : ℕ) : (a (n + 1) : ℤ) * 9 = 10 ^ (2 * (n + 1) + 1) - 1 - 90 * 10 ^ (n + 1) := by
    have h (k : ℕ) : (k : ℤ) - ↑(n + 1) ≠ -1 ↔ k ≠ n := by omega
    simp only [a, state_succ, decide_eq_true_eq, h, ← sum_filter, filter_ne']
    push_cast
    have hs := sum_range_reflect (fun k => (10 : ℤ) ^ k) (2 * (n + 1) + 1)
    simp only [Nat.add_sub_cancel] at hs
    rw [sum_erase_eq_sub (mem_range.mpr (by omega)), hs, sub_mul,
      show 2 * (n + 1) - n = n + 2 by omega]
    linear_combination geom_sum_mul (10 : ℤ) (2 * (n + 1) + 1)
  have R (p : ℕ) : (a (p + 4) : ℤ) = 111 * a (p + 3) - 1110 * a (p + 2) + 1000 * a (p + 1) := by
    have := F (p + 3); have := F (p + 2)
    have := F (p + 1); have := F p
    ring_nf at *
    linarith
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [show n = n - 4 + 4 by omega]
    exact R (n - 4)
  ext n
  simp only [show ((1 - X) * (1 - 10 * X) * (1 - 100 * X) : ℤ⟦X⟧) =
      X ^ 0 * C 1 + X ^ 1 * C (-111) + X ^ 2 * C 1110 + X ^ 3 * C (-1000) by simp; ring,
    show (1 - 100 * X + 10000 * X ^ 2 - 10000 * X ^ 3 : ℤ⟦X⟧) =
      X ^ 0 * C 1 + X ^ 1 * C (-100) + X ^ 2 * C 10000 + X ^ 3 * C (-10000) by simp; ring,
    mul_add, ← mul_assoc, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  match n with
  | 0 | 1 | 2 | 3 => decide
  | m + 4 => simp; linarith [R m]
