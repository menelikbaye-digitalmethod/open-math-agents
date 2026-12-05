import OMAStatements.S_oeis_a174655

open OMA.S_oeis_a174655 PowerSeries

theorem tc : ∀ m : ℕ, 2 * tail m = (-1 : ℤ) ^ (m + 1) + 4 * (m : ℤ) ^ 2 + 16 * m + 21
  | 0 | 1 | 2 | 3 => by norm_num [tail]
  | n + 4 => by
    rw [tail]; push_cast; linear_combination (norm := (push_cast; ring)) 2 * tc (n + 3) - 2 * tc (n + 1) + tc n

theorem ac (n : ℕ) : 12 * a (n + 2) = 3 * (-9 + (-1 : ℤ) ^ n) + 34 * (n + 2 : ℤ) - 12 * (n + 2 : ℤ) ^ 2 + 8 * (n + 2 : ℤ) ^ 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a]
    show 12 * (a (n+2) + tail n) = _
    push_cast
    linear_combination ih + 6 * tc n

theorem OMA.solution : type_of% @OMA.S_oeis_a174655.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    push_cast
    linear_combination ac m
  ring_nf
  ext k
  rw [show (X * mk a : ℤ⟦X⟧) = X ^ 1 * mk a by simp]
  have h3 : (3 : ℤ⟦X⟧) = C 3 := by simp
  have h2 : (2 : ℤ⟦X⟧) = C 2 := by simp
  simp only [map_add, map_sub, map_neg, h3, h2, coeff_mul_C,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_X]
  rcases lt_or_ge k 7 with h | h
  · interval_cases k <;> decide
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp
  have := ac (m + 1)
  have := ac (m + 2)
  have := ac (m + 3)
  have := ac (m + 4)
  have := ac (m + 5)
  push_cast [pow_succ] at *
  linarith [ac m]
