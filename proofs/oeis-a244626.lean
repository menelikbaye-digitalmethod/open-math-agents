import OMAStatements.S_oeis_a244626
-- Golfed: Euler's criterion via legendreSym.eq_pow and the second supplement legendreSym.at_two.
theorem OMA.solution : type_of% @OMA.S_oeis_a244626.main := fun p hp h => by
  have := Fact.mk hp
  have e := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight, show p / 2 = (p - 1) / 2 by omega] at e
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_ofNat, ← e]
  rcases h with h | h <;> simp [h, show p % 2 = 1 by omega, ZMod.neg_val, ZMod.val_one]
