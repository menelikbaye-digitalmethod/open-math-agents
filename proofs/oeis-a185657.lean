import OMAStatements.S_oeis_a185657

theorem OMA.solution : type_of% @OMA.S_oeis_a185657.main := by
  rintro n ⟨-, h, -⟩
  have := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.add_mod (n^2), Nat.pow_mod] at this
  exact (by decide : ∀ r < 43, ((r^2%43 + r%43)%43 + 41%43)%43 = 0 → r = 1 ∨ r = 41) _ (n.mod_lt (by omega)) (by simpa using this)
