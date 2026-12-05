import OMAStatements.S_oeis_a187916

open OMA.S_oeis_a187916

theorem s (j : ℕ) : (catalan (j + 1) : ℚ) = (4 * j + 2) / (j + 2) * catalan j := by
  have h := succ_mul_catalan_eq_centralBinom (j + 1)
  have g := succ_mul_catalan_eq_centralBinom j
  have := Nat.succ_mul_centralBinom_succ j
  qify at *
  field_simp
  apply mul_left_cancel₀ j.cast_add_one_ne_zero
  linear_combination (j+1) * h + this - 2 * (2 * j + 1) * g
  
theorem OMA.solution : type_of% @OMA.S_oeis_a187916.main := by
  intro n hn
  obtain ⟨p, rfl | rfl⟩ : ∃ p, n = 2*p+5 ∨ n = 2*p+6 := ⟨(n-5)/2, by omega⟩ <;>
  simp [a, Nat.mul_add_div] <;> qify [s] <;> field_simp <;> ring
