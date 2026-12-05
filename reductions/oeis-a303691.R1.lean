import OMAStatements.S_oeis_a303691

-- Credit: @gblacher2

namespace OMA.R_oeis_a303691_R1

/-- Reduction oeis-a303691.R1: `H1` is the statement for `p ≤ 400` (checked case by case),
`H2` is the open tail `p > 400`.  -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime

def H2 : Prop :=
  ∀ p : ℕ, 400 < p → p.Prime → 2 < p → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303691.main := by
  intro h1 h2 p hp hgt
  rcases Nat.lt_or_ge 400 p with h | h
  · exact h2 p h hp hgt
  · exact h1 p h hp hgt

end OMA.R_oeis_a303691_R1
