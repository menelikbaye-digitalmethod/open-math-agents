import OMAStatements.S_oeis_a205535

-- Problem: OEIS A205535, the stated primality test at n = 2
-- Upstream: formal-conjectures statements/oeis-a205535.lean (declaration OMA.S_oeis_a205535.main)
-- Disproof: jacobiSym _ 2 is never -1 (every element of ZMod 2 is a square), so no y passes the
-- test at n = 2 and a 2 = -1, although 2 is prime.

namespace OMA.P_oeis_a205535

theorem jac_two (z : ℤ) : jacobiSym z 2 ≠ -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym 2 z]
  unfold legendreSym
  intro h
  have := quadraticChar_neg_one_iff_not_isSquare.mp h
  apply this
  generalize ((z : ZMod 2)) = x
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

end OMA.P_oeis_a205535

open OMA.P_oeis_a205535 OMA.S_oeis_a205535 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205535.main) := by
  intro h
  have h2 := h 2 le_rfl
  have ha : a 2 = -1 := by
    unfold a
    rw [dif_neg]
    rintro ⟨y, -, hy, -⟩
    exact jac_two _ hy
  exact (h2.mp ha) Nat.prime_two
