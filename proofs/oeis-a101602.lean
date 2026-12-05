import OMAStatements.S_oeis_a101602

open OMA.S_oeis_a101602 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a101602.main := by
  have hc : (X : PowerSeries ℤ) * c ^ 2 = c - 1 := by
    ext (_ | n)
    · simp [c]
    · rw [coeff_succ_X_mul, sq, coeff_mul]
      simp [c, catalan_succ']
  have ha : ∀ n, a n = 3 ^ n * ((catalan (n + 3) : ℤ) - 2 * catalan (n + 2)) := fun n => by
    have h := congrArg (coeff (n + 3)) (by linear_combination (X * (X * c ^ 2 + c - 1) + 1) * hc :
      (X : PowerSeries ℤ) ^ 3 * c ^ 4 = c - 1 - X * (c + c - 1))
    rw [coeff_X_pow_mul', if_pos (by omega)] at h
    simp [c, coeff_one, coeff_succ_X_mul] at h
    rw [a, ← map_pow, coeff_rescale]; simp only [c] at h ⊢; rw [h]; ring
  have r : ∀ k, (catalan (k + 1) : ℚ) = 2 * (2 * k + 1) * catalan k / (k + 2) := fun k => by
    have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
    have h2 := succ_mul_catalan_eq_centralBinom k
    have h3 := Nat.succ_mul_centralBinom_succ k
    qify at h1 h2 h3
    rw [eq_div_iff (by positivity)]
    exact (mul_left_cancel₀ (by positivity : (k : ℚ) + 1 ≠ 0)
      (by linear_combination (k + 1 : ℚ) * h1 + h3 - 2 * (2 * k + 1) * h2 :
        ((k : ℚ) + 1) * (catalan (k + 1) * (k + 2)) = (k + 1) * (2 * (2 * k + 1) * catalan k)))
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Int.cast_injective (α := ℚ) ?_
  simp only [ha, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast
  simp only [r]
  push_cast
  field_simp
  ring
