import OMAStatements.S_oeis_a372991

open OMA.S_oeis_a372991 in

theorem OMA.solution : type_of% @OMA.S_oeis_a372991.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have positivePair (n : ℕ) : 0 < a n ∧ 0 < a (n + 1) := by
    induction n with
    | zero => simp [a]
    | succ n ih => exact ⟨ih.2, div_pos (by positivity) (mul_pos ih.2 ih.1)⟩
  obtain ⟨_, _⟩ := positivePair k
  simp [a, mul_add, Nat.factorial_succ]
  field_simp
  ring
