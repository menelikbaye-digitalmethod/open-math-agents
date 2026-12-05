import OMAStatements.S_oeis_a244628
-- Credit: @AkiRA-COM-FP
theorem OMA.solution : type_of% @OMA.S_oeis_a244628.main := by
  intro p hp hm
  have := Fact.mk hp
  have hs : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hm with h | h <;> simp [h, show p % 2 = 1 by omega]
  have h : ((2 ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    simpa [hs, show (p - 1) / 2 = p / 2 by omega] using (legendreSym.eq_pow p 2).symm
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
