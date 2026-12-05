import OMAStatements.S_oeis_a263977

-- Credit: @gblacher2

namespace OMA.R_oeis_a263977_R1

/-- Reduction oeis-a263977.R1: `H1` is the statement for `k ≤ 300` (checked case by case),
`H2` is the open tail `k > 300`.  -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → 0 < k → Even k → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 0 < k → Even k → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263977.main := by
  intro h1 h2 k hk0 hev
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hk0 hev
  · exact h1 k h hk0 hev

end OMA.R_oeis_a263977_R1
