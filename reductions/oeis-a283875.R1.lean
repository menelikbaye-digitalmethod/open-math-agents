import OMAStatements.S_oeis_a283875

-- Credit: @gblacher2

namespace OMA.R_oeis_a283875_R1

/-- Reduction oeis-a283875.R1: `H1` is the statement for `n ≤ 300` (checked case by case),
`H2` is the open tail `n > 300`.  -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, OMA.S_oeis_a283875.IsTwinPrime p) ∧ l.sum = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, OMA.S_oeis_a283875.IsTwinPrime p) ∧ l.sum = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283875.main := by
  intro h1 h2 n h7
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h7
  · exact h1 n h h7

end OMA.R_oeis_a283875_R1
