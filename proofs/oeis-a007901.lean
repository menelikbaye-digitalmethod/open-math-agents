import OMAStatements.S_oeis_a007901

theorem c (k : ℕ) : (k+2:ℤ) * catalan (k+1) = 2*(2*k+1) * catalan k := by
  have h := Nat.succ_mul_centralBinom_succ k
  simp [← succ_mul_catalan_eq_centralBinom] at h
  nlinarith

open OMA.S_oeis_a007901 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007901.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  linear_combination (norm := (simp [e, s]; ring)) (k+5)*k*a.eq_5 (k+4) - 2*(k+2)*(2*k+3)*a.eq_5 (k+3) - 2*(k*c (k+3) - 3*(k+1)*c (k+2) + (k+2)*c (k+1))
