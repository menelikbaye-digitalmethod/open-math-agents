import OMAStatements.S_oeis_a141353

theorem OMA.solution : type_of% @OMA.S_oeis_a141353.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j : ℤ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    have := Nat.succ_mul_centralBinom_succ j
    simp only [←succ_mul_catalan_eq_centralBinom] at this
    exact_mod_cast Nat.eq_of_mul_eq_mul_left j.succ_pos (by ring_nf at this ⊢; linarith)
  linear_combination (norm := simp [OMA.S_oeis_a141353.a,add_assoc] <;> ring)
    r (k+3) - 4 * r (k+2) + 4 * r (k+1)
