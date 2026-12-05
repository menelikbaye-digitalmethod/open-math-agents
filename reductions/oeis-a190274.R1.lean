import OMAStatements.S_oeis_a190274

/-! Reduction of A190274 (for every odd prime p there are primes p1 < p2 with p p1 = p1 + p2 + 1) to the finite range p at most 400 and the open tail p greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a190274_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190274.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a190274_R1
