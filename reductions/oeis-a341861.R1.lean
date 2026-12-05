import OMAStatements.S_oeis_a341861

-- Reduction oeis-a341861.R1: finite range p ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a341861_R1



/-- The statement for all p up to 300. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 300 → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

/-- The statement for all p above 300. -/
def H2 : Prop := ∀ p : ℕ, 300 < p → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341861.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a341861_R1
