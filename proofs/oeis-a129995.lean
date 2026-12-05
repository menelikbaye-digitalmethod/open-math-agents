import OMAStatements.S_oeis_a129995

open OMA.S_oeis_a129995 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129995.main := by
  intro n
  obtain ⟨c, h⟩ : 24 ∣ numerator n := (ZMod.natCast_eq_zero_iff _ _).1 (by simp [numerator]; generalize (n : ZMod 24) = x; revert x; decide)
  exact ⟨c, by simp [a, h, Nat.factorial]⟩
