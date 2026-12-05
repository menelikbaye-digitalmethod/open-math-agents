import OMAStatements.S_oeis_a191017

theorem OMA.solution : type_of% @OMA.S_oeis_a191017.main := by
  intro p _
  rw [OMA.S_oeis_a191017.kron14, show ((p : ℤ) : ZMod 8) = ((p % 56 : ℕ) : ℤ) by
    rw [ZMod.intCast_eq_intCast_iff']; omega,
    jacobiSym.mod_left' (a₂ := ↑(p % 56)) (by omega)]
  have := Nat.mod_lt p (by decide : 0 < 56)
  interval_cases p % 56 <;> norm_num [OMA.S_oeis_a191017.S]
