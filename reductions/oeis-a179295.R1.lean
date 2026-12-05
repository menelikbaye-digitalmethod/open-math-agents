import OMAStatements.S_oeis_a179295

/-! Reduction of A179295 (for every prime p some prime q makes p + q + 1 prime) to the finite range p at most 400 and the open tail p greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a179295_R1

/-- The finite range. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179295.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a179295_R1
