import OMAStatements.S_oeis_a307213

-- Credit: @gblacher2

namespace OMA.R_oeis_a307213_R1

/-- Reduction oeis-a307213.R1: `H1` is the statement for `j ≤ 300` (checked case by case),
`H2` is the open tail `j > 300`.  -/
def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a307213.start j ≤ p ∧ p < OMA.S_oeis_a307213.start j + (j + 3)

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a307213.start j ≤ p ∧ p < OMA.S_oeis_a307213.start j + (j + 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307213.main := by
  intro h1 h2 j
  rcases Nat.lt_or_ge 300 j with h | h
  · exact h2 j h 
  · exact h1 j h 

end OMA.R_oeis_a307213_R1
