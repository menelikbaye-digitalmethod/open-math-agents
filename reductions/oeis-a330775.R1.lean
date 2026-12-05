import OMAStatements.S_oeis_a330775

/-! Reduction of A330775 (for every prime p some even m with 0 < m at most p makes m p + 1 prime) to the finite range p at most 400 and the open tail p greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a330775_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ (m * p + 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ (m * p + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330775.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a330775_R1
