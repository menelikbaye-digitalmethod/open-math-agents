import OMAStatements.S_oeis_a164704

theorem OMA.solution : type_of% @OMA.S_oeis_a164704.main := by
  rintro n ⟨-, ⟨m, q, r, -, -, rfl, h⟩, -⟩
  have := congrArg (· % 9) h
  simp [Nat.pow_mod, Nat.add_mod, Nat.mul_mod] at this
  exact (by decide : ∀ x < 9, x^2%9 = x → x = 0 ∨ x = 1) _ ((q+r).mod_lt (by omega)) (by rw [Nat.add_mod]; simpa using this)
