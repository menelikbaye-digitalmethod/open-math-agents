import OMAStatements.S_oeis_a190275

-- Reduction oeis-a190275.R1: finite range p ≤ 400 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a190275_R1



/-- The statement for all p up to 400. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ p * q = q + r + 1

/-- The statement for all p above 400. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 2 < p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ p * q = q + r + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190275.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a190275_R1
