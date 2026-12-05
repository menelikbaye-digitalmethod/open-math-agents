import OMAStatements.S_oeis_a000781

/-! Express each term of the recurrence as a difference of consecutive Catalan numbers.
The resulting identity is a linear combination of five Catalan recurrences. -/

open OMA.S_oeis_a000781 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000781.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j : ℤ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have c (j : ℕ) : (a (j + 1) : ℤ) = 3 * catalan (j + 1) - catalan j - 1 := by
    have := Nat.pos_of_mul_pos_left ((succ_mul_catalan_eq_centralBinom j).symm ▸ j.centralBinom_pos)
    have : catalan j ≤ catalan (j + 1) := by zify; nlinarith [r j]
    simp [a]
    omega
  simp [c, add_assoc]
  grind
