import OMAStatements.S_oeis_a367121

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a367121.main := by
  intro n
  have h2 : (17*n^4 + 38*n^3 + 43*n^2 + 28*n + 8) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  have hd : (2:ℕ) ∣ (17*n^4 + 38*n^3 + 43*n^2 + 28*n + 8) := Nat.dvd_of_mod_eq_zero h2
  simp only [OMA.S_oeis_a367121.a]
  rw [Nat.cast_div hd (by norm_num)]
  push_cast
  ring
